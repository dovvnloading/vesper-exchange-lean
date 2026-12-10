import Vesper.Rules
import Vesper.Prices

/-!
# The comparison

`cases.txt` holds the game's own answers for a grid of inputs, one to a line. Each line is worked
out again here from the model and the two are compared. Any difference fails the run.
-/

open Vesper

def toI (s : String) : Int := s.toInt?.getD 0
def toN (s : String) : Nat := s.toNat?.getD 0
def toF (s : String) : Float := Float.ofInt (toI s)

/-- A whole-valued float as a whole number. -/
def fI (x : Float) : Int :=
  if x < 0 then -(((-x).toUInt64.toNat : Nat) : Int) else (((x.toUInt64.toNat : Nat)) : Int)

def b01 (b : Bool) : Nat := if b then 1 else 0

def companyAt (i : Nat) : Company := companies.getD i ⟨"?", false, 1, 0, 0, 0, 0, 1, 0, false⟩
def placementAt (i : Nat) : Placement := placements.getD i ⟨"?", 0, 0, 0⟩
def tapeAt (i : Nat) : Tape := tapes.getD i ⟨[], []⟩

def companyRow (i : Nat) (c : Company) : String :=
  s!"C {i} {c.id} {c.base} {c.drift} {c.vol} {c.beta} {c.pays} {c.depth} {c.pe} {b01 c.bubble} {b01 c.vbx}"

def ruleRow (r : Rule) : String :=
  s!"N {r.kind} {r.perm} " ++ " ".intercalate (r.moves.map fun m => s!"{m.1}:{m.2}")

def placementRow (i : Nat) (p : Placement) : String := s!"Q {i} {p.par} {p.units} {p.rate}"

/-- The model's line for the same inputs as the game's line. -/
def answer (ws : List String) : String :=
  match ws with
  | ["C", i, _, _, _, _, _, _, _, _, _, _] => companyRow (toN i) (companyAt (toN i))
  | "N" :: kind :: _ =>
    match rules.find? (fun r => r.kind == kind) with
    | some r => ruleRow r
    | none => s!"N {kind} is not in the model"
  | ["Q", i, _, _, _] => placementRow (toN i) (placementAt (toN i))
  | ["P", seed, ci, t, scen, _] =>
    let v := priceCents (toN seed).toUInt32 (tapeAt (toN scen)) (companyAt (toN ci)) (toF t / 100)
    s!"P {seed} {ci} {t} {scen} {fI v}"
  | ["D", seed, ci, t, scen, _] =>
    let v := dividendCents (toN seed).toUInt32 (tapeAt (toN scen)) (companyAt (toN ci)) (toF t / 100)
    s!"D {seed} {ci} {t} {scen} {fI v}"
  | ["R", seed, ci, j, _, _] =>
    let c := companyAt (toN ci)
    let sd := (toN seed).toUInt32
    let k := (toN j).toUInt32
    s!"R {seed} {ci} {j} {fI (surprise sd c k)} {whisper sd c k}"
  | ["X", age, perm, _] => s!"X {age} {perm} {fI (roundF (shockLevel (toF age) (toF perm / 100) * 1000000))}"
  | ["F", x, age, _] => s!"F {x} {age} {fI (roundF (pressureAt (toF x) (toF age) * 1000))}"
  | ["B", ci, cents, shares, pressure, _] =>
    s!"B {ci} {cents} {shares} {pressure} {buyCost (companyAt (toN ci)).depth (toN cents * toN shares) (toI pressure * 100)}"
  | ["S", ci, cents, shares, pressure, _] =>
    s!"S {ci} {cents} {shares} {pressure} {sellProceeds (companyAt (toN ci)).depth (toN cents * toN shares) (toI pressure * 100)}"
  | ["U", i, c, _, _, _] =>
    let p := placementAt (toN i)
    s!"U {i} {c} {unitPrice p (toN c)} {unitExit p (toN c)} {unitPays p (toN c)}"
  | ["T", amount, rate, days, _] => s!"T {amount} {rate} {days} {certInterest (toN amount) (toN rate) (toN days)}"
  | ["L", loan, _] => s!"L {loan} {loanInterest (toN loan)}"
  | ["K", amount, _] => s!"K {amount} {breakFee (toN amount)}"
  | ["G", deeds, _] => s!"G {deeds} {loanLimit (toN deeds)}"
  | ["A", cents, shares, _] => s!"A {cents} {shares} {marginFor (toN cents * toN shares)}"
  | _ => "a line the model does not know"

def kinds : List (String × String) := [
  ("C", "listings table"), ("N", "news rules table"), ("Q", "businesses table"),
  ("P", "prices (seed, clock, news, mania, mood)"), ("D", "dividends"), ("R", "reports and whispers"),
  ("X", "how news enters and fades"), ("F", "how order pressure eases"),
  ("B", "cost of a buy"), ("S", "proceeds of a sale"), ("A", "margin on a short"),
  ("U", "unit price, hand-back and daily pay"), ("T", "certificate interest"), ("L", "loan interest"),
  ("K", "early-cashing fee"), ("G", "loan limit")]

/-- One decimal place, for a figure that is not negative. -/
def one (x : Float) : String :=
  let n := (roundF (x * 10)).toUInt64.toNat
  s!"{n / 10}.{n % 10}"

def main (args : List String) : IO UInt32 := do
  let path := args.headD "cases.txt"
  let text ← IO.FS.readFile path
  let lines := (text.splitOn "\n").filter (fun l => l != "")
  let mut total : Nat := 0
  IO.println "THE GAME AGAINST THE MODEL"
  for (kind, label) in kinds do
    let mine := lines.filter (fun l => (l.splitOn " ").headD "" == kind)
    let wrong := mine.filter (fun l => answer (l.splitOn " ") != l)
    IO.println s!"  {label}: {mine.length} compared, {wrong.length} differ"
    for l in wrong.take 6 do
      IO.println s!"      game  {l}"
      IO.println s!"      model {answer (l.splitOn " ")}"
    total := total + wrong.length
  let count (k : String) : Nat := (lines.filter (fun l => (l.splitOn " ").headD "" == k)).length
  let tables := count "C" == companies.length && count "N" == rules.length && count "Q" == placements.length
  IO.println s!"  tables the same length on both sides: {tables}"

  IO.println ""
  IO.println "THE NEWS TABLE"
  let ids := companies.map (fun c => c.id)
  let strangers := (rules.map (fun r => r.moves.filter (fun m => !ids.contains m.1))).flatten
  IO.println s!"  moves that name no listing: {strangers.length}"
  let biggest := (rules.map (fun r => r.moves.map (fun m => m.2.natAbs))).flatten.foldl max 0
  IO.println s!"  largest single move: {biggest} parts in 10,000 (a price cannot be taken to nothing by one line)"
  for c in companies do
    let ks := (rules.map (fun r => (r.moves.filter (fun m => m.1 == c.id)).map (fun m => m.2))).flatten
    let ups := (ks.filter (fun k => k > 0)).length
    let downs := (ks.filter (fun k => k < 0)).length
    let note := if ups == 0 && downs == 0 then "  <- no news moves it" else if downs == 0 then "  <- news only ever lifts it" else if ups == 0 then "  <- news only ever lowers it" else ""
    IO.println s!"  {c.id}: {ups} kinds of news lift it, {downs} lower it{note}"

  IO.println ""
  IO.println "THE MOOD: the furthest it can carry a price from its value"
  for c in companies do
    let top := Float.exp (c.volF * 0.116 + c.betaF * 0.072)
    IO.println s!"  {c.id}: +{one ((top - 1) * 100)}% / -{one ((1 - 1 / top) * 100)}%"

  IO.println ""
  IO.println "THE SAME NEWS AGAIN: what repeats inside two days add up to, in parts in 10,000"
  for (k, what) in [(140, "a broken fixture, on the contractor"), (900, "a van robbery, on the carrier"), (250, "a hold-up, on the insurer")] do
    let sum (n : Nat) : Nat := (List.range n).foldl (fun s r => s + repeatK k r) 0
    IO.println s!"  {what}: once {sum 1}, four times {sum 4}, ten times {sum 10}, thirty-two times {sum 32}"

  IO.println ""
  IO.println "ONE ORDER AGAINST THE SAME ORDER CUT UP (the contractor at $20.00, depth $9,000)"
  let whole := buyCost 9000 2000000 0
  let halves := buyCost 9000 1000000 0 + buyCost 9000 1000000 1000000
  let eight := (List.range 8).foldl (fun (s : Nat) (i : Nat) => s + buyCost 9000 250000 ((i : Int) * 250000)) 0
  let eightOld := 8 * buyCostOld 9000 250000
  IO.println s!"  $20,000 as one order: ${whole}. As two: ${halves}. As eight: ${eight}."
  IO.println s!"  Under the rule first shipped, as two: ${2 * buyCostOld 9000 1000000}; as eight: ${eightOld}."

  IO.println ""
  IO.println "THE LARGEST HOLDING ($250,000) SOLD AS ONE ORDER"
  for c in companies do
    let cap : Nat := 25000000
    let safe := decide (cap ≤ 9980 * c.depth)
    let got := sellProceeds c.depth cap 0
    IO.println s!"  {c.id}: brings ${got}; every share of it sells above nothing: {safe}"

  IO.println ""
  IO.println "THE SMALL BUSINESS DESK on an ordinary day"
  for p in placements do
    let price := unitPrice p 100
    let pay := unitPays p 100
    let fee := price - unitExit p 100
    IO.println s!"  {p.name}: unit ${price}, pays ${pay} a morning ({one (pay.toFloat / price.toFloat * 100)}% a day), the 8% is earned back in {cdiv fee pay} mornings; all {p.units} units cost ${price * p.units}"
  let allIn := placements.foldl (fun s p => s + unitPrice p 100 * p.units) 0
  let allPay := placements.foldl (fun s p => s + unitPays p 100 * p.units) 0
  IO.println s!"  every unit of every business: ${allIn}, paying ${allPay} a morning; the loan's interest on that much would be ${loanInterest allIn}"

  IO.println ""
  if total == 0 && tables && strangers.length == 0 then
    IO.println "RESULT: the game and the model agree on every line."
    return 0
  else
    IO.println s!"RESULT: {total} lines differ."
    return 1
