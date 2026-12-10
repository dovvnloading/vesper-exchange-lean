import Vesper.Rules

/-!
# The price of a listing, a second time

The game works a price out in floating point from its seed, the clock and the news on the tape.
This is the same sum written again from the design, so that the two can be compared number for
number. Nothing here is proved; it is run.
-/

namespace Vesper

/-- Seconds in one day of the city's clock, and in one hour of it. -/
def DAY : Float := 2880
def HOUR : Float := 120

def mix (a b : UInt32) (c : UInt32 := 0) : UInt32 :=
  let h := ((a ^^^ 0x9e3779b1) * 0x85ebca6b) ^^^ ((b + 0x7f4a7c15) * 0xc2b2ae35) ^^^ ((c + 0x165667b1) * 0x27d4eb2f)
  let h := h ^^^ (h >>> 15)
  let h := h * 0x2c1b3c6d
  let h := h ^^^ (h >>> 12)
  let h := h * 0x297a2d39
  h ^^^ (h >>> 15)

def code (s : String) : UInt32 :=
  s.foldl (fun h ch => (h ^^^ ch.val) * 16777619) 2166136261

/-- A fixed number from 0 to 1 for a seed, a name and two counters. -/
def unitF (seed : UInt32) (name : String) (a : UInt32 := 0) (b : UInt32 := 0) : Float :=
  (mix (mix seed (code name)) a b).toNat.toFloat / 4294967296

def smooth (x : Float) : Float :=
  if x <= 0 then 0 else if x >= 1 then 1 else x * x * (3 - 2 * x)

/-- A smooth wave from -1 to 1. -/
def wave (seed : UInt32) (name : String) (x : Float) : Float :=
  let i := x.floor
  let f := x - i
  let u := f * f * (3 - 2 * f)
  let k := mix seed (code name)
  let v (n : Float) : Float := (mix k n.toUInt32).toNat.toFloat / 2147483648 - 1
  v i + (v (i + 1) - v i) * u

def marketMood (seed : UInt32) (t : Float) : Float :=
  0.012 * wave seed "m1" (t / (9 * HOUR)) + 0.024 * wave seed "m2" (t / (2.6 * DAY)) + 0.036 * wave seed "m3" (t / (9 * DAY))

def Company.driftF (c : Company) : Float := c.drift.toFloat / 10000
def Company.volF (c : Company) : Float := c.vol.toFloat / 100
def Company.betaF (c : Company) : Float := c.beta.toFloat / 10
def Company.paysF (c : Company) : Float := c.pays.toFloat / 10000

def swing (seed : UInt32) (c : Company) (t : Float) : Float :=
  c.volF * (0.012 * wave seed (c.id ++ "1") (t / (3 * HOUR)) + 0.02 * wave seed (c.id ++ "2") (t / (11 * HOUR))
    + 0.034 * wave seed (c.id ++ "3") (t / (1.9 * DAY)) + 0.05 * wave seed (c.id ++ "4") (t / (6.3 * DAY)))
    + c.betaF * marketMood seed t

structure Shock where
  c : String
  time : Float
  k : Float
  perm : Float

/-- How much of a piece of news is in the price `age` seconds after it. -/
def shockLevel (age perm : Float) : Float :=
  if age <= 0 then 0
  else if age < 5 * HOUR then smooth (age / (5 * HOUR))
  else perm + (1 - perm) * Float.pow 0.5 ((age - 5 * HOUR) / (20 * HOUR))

def shockFactor (shocks : List Shock) (id : String) (t : Float) : Float :=
  shocks.foldl (fun f s => if s.c == id then f * (1 + s.k * shockLevel (t - s.time) s.perm) else f) 1

/-- What a mania has done to the price. -/
def maniaMult (seed : UInt32) (c : Company) (t : Float) : Float :=
  if !c.bubble then 1 else Id.run do
    let day : Float := if t / DAY > 0 then t / DAY else 0
    let mut start : Float := 0
    let mut cycle : Nat := 0
    let mut length : Float := 7 + unitF seed c.id 0 1 * 9
    while day >= start + length && cycle < 600 do
      start := start + length
      cycle := cycle + 1
      length := 7 + unitF seed c.id cycle.toUInt32 1 * 9
    let cy := cycle.toUInt32
    let phase := (day - start) / length
    let peak := 0.8 + Float.pow (unitF seed c.id cy 2) 1.5 * 1.45
    let pop := 0.5 + unitF seed c.id cy 3 * 0.42
    if phase < pop then
      return Float.pow peak (phase / pop)
    else
      let gone := (phase - pop) * length
      let rest := 1 + (peak - 1) * 0.08
      let tail := 1 + (rest - 1) * (1 - (phase - pop) / (1 - pop))
      return peak + (tail - peak) * smooth (gone / 0.14)

structure Tape where
  shocks : List Shock
  level : List (String × Float)

def Tape.levelOf (tape : Tape) (id : String) : Float :=
  match tape.level.find? (fun e => e.1 == id) with
  | some e => e.2
  | none => 1

def valueOf (seed : UInt32) (tape : Tape) (c : Company) (t : Float) : Float :=
  let tt : Float := if t > 0 then t else 0
  c.base.toFloat * Float.exp (c.driftF * tt / DAY) * tape.levelOf c.id * shockFactor tape.shocks c.id t * maniaMult seed c t

/-- Halves up, as the game rounds. -/
def roundF (x : Float) : Float := Float.floor (x + 0.5)

/-- The price, in cents. -/
def priceCents (seed : UInt32) (tape : Tape) (c : Company) (t : Float) : Float :=
  let cents := roundF (valueOf seed tape c t * Float.exp (swing seed c t) * 100)
  if cents < 25 then 25 else cents

/-- The dividend for a share, in cents. -/
def dividendCents (seed : UInt32) (tape : Tape) (c : Company) (t : Float) : Float :=
  roundF (valueOf seed tape c t * c.paysF * 3 * 100)

/-- The part of a report nobody can know beforehand, in thousandths of the price. -/
def surprise (seed : UInt32) (c : Company) (index : UInt32) : Float :=
  let u := unitF seed c.id index 11 * 2 - 1
  roundF (u * Float.sqrt (Float.abs u) * 0.09 * 1000)

/-- What the Register's desk hears: right three times in four. -/
def whisper (seed : UInt32) (c : Company) (index : UInt32) : Int :=
  let s := surprise seed c index / 1000
  if Float.abs s < 0.008 then 0
  else
    let right : Bool := decide (unitF seed c.id index 12 < 0.75)
    let up : Bool := decide (s > 0)
    if up == right then 1 else -1

/-- Pressure eases by half every three hours. -/
def pressureAt (x age : Float) : Float :=
  x * Float.pow 0.5 ((if age > 0 then age else 0) / (3 * HOUR))

/-- The two tapes the comparison uses: an empty one, and one with news on it. -/
def tapes : List Tape := [
  ⟨[], []⟩,
  ⟨[⟨"ANCR", 3000, -0.09, 0.15⟩, ⟨"HMA", 3000, -0.05, 0.15⟩, ⟨"PWC", 9000, 0.014, 0.15⟩, ⟨"PWC", 9400, 0.0082, 0.15⟩,
    ⟨"CRWN", 20000, 0.025, 0.5⟩, ⟨"SFL", 30000, -0.03, 0⟩, ⟨"GRBL", 40000, 0.0823, 1⟩, ⟨"VER", 61000, 0.025, 0.15⟩],
   [("HMA", 0.97), ("PWC", 1.0345)]⟩]

end Vesper
