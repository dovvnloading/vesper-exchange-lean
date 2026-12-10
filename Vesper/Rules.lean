/-!
# The rules of the money, in whole numbers

The broker, the bank and the Small Business Desk of the Vesper Bay Exchange, written as exact
arithmetic. Money is whole dollars. A price is in cents. The value of an order, `v`, is in cents
(price in cents times shares). `depth` is in dollars: the size of one order that moves its own
price by 1%. The pressure `x` is in cents: what the account has lately bought (+) or sold (-) in
one name.
-/

namespace Vesper

/-- Division rounded up. -/
def cdiv (a d : Nat) : Nat := (a + d - 1) / d

/-- Division rounded to the nearest whole number, halves up. -/
def rdiv (a d : Nat) : Nat := (2 * a + d) / (2 * d)

/-! ## The broker -/

/-- The square of the pressure that leans against an order. Pressure the other way counts for nothing. -/
def push (y : Int) : Nat := y.toNat * y.toNat

/-- What the size of a buy adds to its cost, in cents squared: the pressure after it less the pressure before. -/
def buyImpact (x : Int) (v : Nat) : Nat := push (x + v) - push x

/-- The same for a sale, which leans the other way. -/
def sellImpact (x : Int) (v : Nat) : Nat := push (v - x) - push (-x)

/-- The common denominator of a cost: a million times the depth. -/
def den (depth : Nat) : Nat := 1000000 * depth

/-- A buy before rounding: the value, a spread of 0.2% and the impact, over `den depth`. -/
def buyNum (depth v : Nat) (x : Int) : Nat := 10020 * (depth * v) + buyImpact x v

/-- A sale before rounding. Below nothing it is nothing. -/
def sellNum (depth v : Nat) (x : Int) : Nat := 9980 * (depth * v) - sellImpact x v

/-- What buying costs, all in: rounded up to the dollar, plus the $8 commission. -/
def buyCost (depth v : Nat) (x : Int) : Nat := cdiv (buyNum depth v x) (den depth) + 8

/-- What selling brings, all in: rounded down to the dollar, less the $8 commission, never below nothing. -/
def sellProceeds (depth v : Nat) (x : Int) : Nat := sellNum depth v x / den depth - 8

/-- The rule as first shipped: each order paid only for its own size. -/
def buyCostOld (depth v : Nat) : Nat := cdiv (10020 * (depth * v) + v * v) (den depth) + 8

/-- The margin posted against a short sale: half of what was sold, to the dollar above. -/
def marginFor (v : Nat) : Nat := cdiv v 200

/-- What is left of a short: the margin and what the sale brought, less what buying back costs now. -/
def shortLeft (margin entry cost : Nat) : Int := (margin : Int) + entry - cost

/-- What a cover pays back. The broker never asks for more than the margin. -/
def coverBack (margin entry cost : Nat) : Nat := margin + entry - cost

/-- The short is bought back when a quarter of the margin, or less, is left. -/
def called (margin entry cost : Nat) : Prop := 4 * shortLeft margin entry cost ≤ margin

/-- The cost carried by `n` shares out of `held` when part of a holding is sold. -/
def basis (cost n held : Nat) : Nat := rdiv (cost * n) held

/-! ## The bank. Rates are parts in ten thousand for a day. -/

def savingsRate : Nat := 5
def loanRate : Nat := 45

/-- Certificates: days held and the rate for each of those days. -/
def terms : List (Nat × Nat) := [(3, 10), (7, 14), (14, 18)]

/-- A certificate's interest, paid at the end, to the dollar below. -/
def certInterest (amount rate days : Nat) : Nat := amount * rate * days / 10000

/-- Kept back when a certificate is cashed early: 2%, to the dollar above. -/
def breakFee (amount : Nat) : Nat := cdiv (amount * 2) 100

/-- A morning's interest on a loan, to the dollar above. -/
def loanInterest (loan : Nat) : Nat := cdiv (loan * 45) 10000

/-- What the bank will lend: $2,500 on a signature and half the price of the deeds, up to $30,000. -/
def loanLimit (deeds : Nat) : Nat := min 30000 ((5000 + deeds + 1) / 2)

/-! ## The Small Business Desk. A condition is in hundredths: 100 is an ordinary day. -/

structure Placement where
  name : String
  /-- The price of one unit on an ordinary day. -/
  par : Nat
  units : Nat
  /-- What a unit pays on an ordinary day, in parts in ten thousand of `par`. -/
  rate : Nat

def placements : List Placement := [
  ⟨"Mercer Diner", 600, 10, 110⟩, ⟨"Lantern Noodle Bar", 450, 10, 120⟩, ⟨"Canal Kitchen", 400, 10, 125⟩,
  ⟨"Union Taproom", 700, 10, 100⟩, ⟨"Quay Fish Market", 500, 12, 130⟩, ⟨"Blue Hour Arcade", 900, 8, 115⟩,
  ⟨"Saint Electric", 1200, 8, 100⟩, ⟨"Harbor Hotel", 1500, 8, 90⟩]

/-- A unit costs from 80% of par, on the worst day, to par. -/
def unitPrice (p : Placement) (c : Nat) : Nat := (p.par * (8000 + 20 * min c 100) + 5000) / 10000

/-- Handing a unit back: the desk keeps 8%. -/
def unitExit (p : Placement) (c : Nat) : Nat := unitPrice p c * 92 / 100

/-- What a unit pays for one day. -/
def unitPays (p : Placement) (c : Nat) : Nat := (p.par * p.rate * c + 500000) / 1000000

/-! ## The listings and the news -/

structure Company where
  id : String
  /-- On the local board, as against the national one. -/
  vbx : Bool
  base : Nat
  /-- Growth in a day, parts in ten thousand. -/
  drift : Nat
  /-- How far the mood carries it, in hundredths. -/
  vol : Nat
  /-- Its share of the whole market's mood, in tenths. -/
  beta : Nat
  /-- Dividend for a day, parts in ten thousand of its value. -/
  pays : Nat
  depth : Nat
  pe : Nat
  bubble : Bool

def companies : List Company := [
  ⟨"HMA", true, 41, 4, 80, 10, 11, 14000, 11, false⟩, ⟨"ANCR", true, 23, 3, 120, 9, 6, 8000, 13, false⟩,
  ⟨"BRSI", true, 17, 5, 110, 7, 5, 9000, 15, false⟩, ⟨"VBPL", true, 52, 2, 45, 6, 14, 20000, 12, false⟩,
  ⟨"SFL", true, 12, 3, 115, 9, 8, 8000, 10, false⟩, ⟨"CRWN", true, 58, 7, 60, 11, 6, 18000, 19, false⟩,
  ⟨"BELL", true, 28, 4, 90, 10, 7, 11000, 12, false⟩, ⟨"VFX", true, 34, 4, 85, 11, 9, 12000, 13, false⟩,
  ⟨"VER", true, 19, 2, 80, 5, 10, 9000, 14, false⟩, ⟨"NITE", true, 14, 5, 125, 12, 4, 8000, 16, false⟩,
  ⟨"PWC", true, 21, 3, 90, 8, 8, 9000, 12, false⟩, ⟨"QUAY", true, 16, 3, 85, 8, 10, 9000, 11, false⟩,
  ⟨"TLMP", false, 112, 12, 80, 12, 0, 90000, 38, false⟩, ⟨"KMQT", false, 31, 6, 170, 12, 0, 50000, 24, false⟩,
  ⟨"FLEA", false, 74, 10, 130, 13, 0, 60000, 60, false⟩, ⟨"SKRD", false, 27, 3, 50, 7, 9, 70000, 12, false⟩,
  ⟨"BYOL", false, 18, 4, 130, 14, 0, 45000, 80, true⟩, ⟨"NILE", false, 96, 4, 140, 14, 0, 60000, 0, true⟩,
  ⟨"GRBL", false, 44, 2, 160, 15, 0, 40000, 0, true⟩]

/-- One kind of news: how much of its move stays for good (hundredths), and whom it moves by how
much at the peak (parts in ten thousand). -/
structure Rule where
  kind : String
  perm : Nat
  moves : List (String × Int)

def rules : List Rule := [
  ⟨"holdup", 15, [("HMA", -250), ("BRSI", 150), ("ANCR", 100), ("VER", 80)]⟩,
  ⟨"holdup-night", 15, [("NITE", -300)]⟩,
  ⟨"holdup-food", 15, [("QUAY", -250)]⟩,
  ⟨"holdup-ferry", 15, [("SFL", -350)]⟩,
  ⟨"holdup-freight", 15, [("VFX", -350)]⟩,
  ⟨"holdup-arms", 15, [("BRSI", -550)]⟩,
  ⟨"van", 15, [("ANCR", -900), ("HMA", -500), ("VER", 250), ("BRSI", 200)]⟩,
  ⟨"damage", 15, [("PWC", 140), ("HMA", -60), ("VBPL", -40)]⟩,
  ⟨"crime-stopped", 15, [("HMA", 120), ("NITE", 60), ("CRWN", 40), ("BRSI", -60)]⟩,
  ⟨"crime-done", 15, [("HMA", -80), ("BRSI", 80), ("CRWN", -30)]⟩,
  ⟨"collision", 15, [("BELL", 150), ("HMA", -100)]⟩,
  ⟨"bent", 15, [("BELL", 120), ("HMA", -80)]⟩,
  ⟨"breakdown", 15, [("BELL", 100)]⟩,
  ⟨"fire-out", 15, [("HMA", 200), ("QUAY", 80)]⟩,
  ⟨"fire-left", 15, [("HMA", -300), ("PWC", 80), ("VER", 100)]⟩,
  ⟨"pursuit", 15, [("BELL", 120), ("HMA", -100), ("VER", 100)]⟩,
  ⟨"race", 15, [("BELL", 150), ("HMA", -80)]⟩,
  ⟨"gunfire", 15, [("BRSI", 300), ("NITE", -250), ("HMA", -200), ("VER", 200), ("CRWN", -80)]⟩,
  ⟨"deed", 50, [("CRWN", 250)]⟩,
  ⟨"parcel", 15, [("VFX", 80)]⟩,
  ⟨"flatpack", 15, [("SKRD", 60)]⟩,
  ⟨"car-order", 15, [("BELL", 200)]⟩,
  ⟨"kumquat", 15, [("KMQT", 120)]⟩,
  ⟨"panes", 15, [("TLMP", 40)]⟩,
  ⟨"flea-sale", 15, [("FLEA", 60), ("BELL", -40)]⟩,
  ⟨"civic", 15, [("PWC", 50)]⟩,
  ⟨"quiet", 15, [("VER", -80), ("PWC", -60), ("BRSI", -40), ("HMA", 60), ("NITE", 50)]⟩,
  ⟨"storm", 0, [("SFL", -300), ("QUAY", -150), ("HMA", -120), ("NITE", -100), ("VFX", -100), ("VBPL", -100), ("PWC", 80)]⟩,
  ⟨"superstorm", 0, [("SFL", -700), ("QUAY", -350), ("HMA", -350), ("NITE", -250), ("VFX", -300), ("VBPL", -250), ("PWC", 300)]⟩,
  ⟨"snow", 0, [("VBPL", 150), ("PWC", 120), ("SFL", -100), ("BELL", 80)]⟩,
  ⟨"blizzard", 0, [("VBPL", 300), ("PWC", 250), ("SFL", -350), ("NITE", -250), ("VFX", -250), ("HMA", -200), ("QUAY", -200)]⟩,
  ⟨"fog", 0, [("SFL", -150), ("VFX", -60)]⟩,
  ⟨"fair", 0, [("SFL", 70), ("NITE", 50), ("QUAY", 50)]⟩]

/-- The same news about the same company inside two days: the `r`-th repeat moves it this much. -/
def repeatK (k r : Nat) : Nat := rdiv (k * 10) (10 + 7 * r)

end Vesper
