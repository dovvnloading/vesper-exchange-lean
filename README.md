# Vesper Bay Exchange: the rules, checked

A Lean 4 model of the in-game money of *Rising Tides: Syndicate*: a stock exchange moved by what
happens in the city, a broker, a bank and a desk that sells units in local businesses.

- `Vesper/Rules.lean` writes the broker's, the bank's and the desk's arithmetic in whole numbers.
- `Vesper/Proofs.lean` proves what those rules guarantee for every price, size and pressure.
- `Vesper/Prices.lean` works a listing's price out a second time, from the design.
- `Check.lean` compares the game's own answers (`cases.txt`) with the model's, line by line.

Lean's core library only; no Mathlib. `lake build` checks the proofs and `lake exe check cases.txt`
runs the comparison. Both run on every push.
