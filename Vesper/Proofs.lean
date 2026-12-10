import Vesper.Rules

/-!
# What the rules guarantee

Each theorem is a property of the rules in `Vesper.Rules` that holds for every price, every size
and every pressure, not for a sample of them.
-/

namespace Vesper

/-! ## Rounding -/

theorem le_cdiv_mul {a d : Nat} (hd : 0 < d) : a ≤ cdiv a d * d := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  have h3 := Nat.mul_comm d ((a + d - 1) / d)
  omega

theorem cdiv_le {a d q : Nat} (hd : 0 < d) (h : a ≤ q * d) : cdiv a d ≤ q := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  have h3 : d * ((a + d - 1) / d) < d * (q + 1) := by
    have h4 := Nat.mul_comm q d
    have h5 := Nat.mul_add d q 1
    omega
  have h6 := Nat.lt_of_mul_lt_mul_left h3
  omega

theorem div_le_cdiv {a d : Nat} (hd : 0 < d) : a / d ≤ cdiv a d := by
  unfold cdiv
  exact Nat.div_le_div_right (by omega)

/-- Rounding two parts up is never less than rounding the whole up. -/
theorem cdiv_add_le {a b d : Nat} (hd : 0 < d) : cdiv (a + b) d ≤ cdiv a d + cdiv b d := by
  apply cdiv_le hd
  have h1 := le_cdiv_mul (a := a) hd
  have h2 := le_cdiv_mul (a := b) hd
  rw [Nat.add_mul]
  omega

/-- Rounding two parts down is never more than rounding the whole down. -/
theorem div_add_le {a b d : Nat} (hd : 0 < d) : a / d + b / d ≤ (a + b) / d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
  have h1 := Nat.div_mul_le_self a d
  have h2 := Nat.div_mul_le_self b d
  omega

/-! ## Pressure -/

theorem push_mono {y z : Int} (h : y ≤ z) : push y ≤ push z := by
  have h1 : y.toNat ≤ z.toNat := by omega
  exact Nat.mul_le_mul h1 h1

theorem push_nonpos {y : Int} (h : y ≤ 0) : push y = 0 := by
  have h0 : y.toNat = 0 := by omega
  simp [push, h0]

/-- Buying `a` and then `b` adds exactly the pressure that buying `a + b` at once adds. -/
theorem buyImpact_split (x : Int) (a b : Nat) :
    buyImpact x (a + b) = buyImpact x a + buyImpact (x + a) b := by
  have h1 : push x ≤ push (x + a) := push_mono (by omega)
  have h2 : push (x + a) ≤ push (x + a + b) := push_mono (by omega)
  have e : x + ((a + b : Nat) : Int) = x + a + b := by omega
  unfold buyImpact
  rw [e]
  omega

/-- The same for sales. -/
theorem sellImpact_split (x : Int) (a b : Nat) :
    sellImpact x (a + b) = sellImpact x a + sellImpact (x - a) b := by
  have h1 : push (-x) ≤ push ((a : Int) - x) := push_mono (by omega)
  have h2 : push ((a : Int) - x) ≤ push ((b : Int) - (x - a)) := push_mono (by omega)
  have e1 : ((a + b : Nat) : Int) - x = (b : Int) - (x - a) := by omega
  have e2 : -(x - (a : Int)) = (a : Int) - x := by omega
  unfold sellImpact
  rw [e1, e2]
  omega

/-! ## The broker -/

/-- With no pressure the rule is the one first shipped: a single order costs what it always did. -/
theorem buyCost_zero (depth v : Nat) : buyCost depth v 0 = buyCostOld depth v := by
  have h1 : push ((0 : Int) + (v : Int)) = v * v := by
    have e : ((0 : Int) + (v : Int)).toNat = v := by omega
    unfold push
    rw [e]
  have h2 : push (0 : Int) = 0 := push_nonpos (by omega)
  unfold buyCost buyCostOld buyNum buyImpact
  rw [h1, h2, Nat.sub_zero]

/-- THE FAULT. Under the rule first shipped, $20,000 of the contractor (depth $9,000) bought as two
orders of $10,000 at the same sitting cost less than bought as one. Size cost nothing to an account
willing to press the button twice. -/
theorem old_rule_rewarded_splitting :
    buyCostOld 9000 1000000 + buyCostOld 9000 1000000 < buyCostOld 9000 2000000 := by decide

/-- THE REPAIR. Cutting a buy in two at one sitting never costs less than the one order: it costs
at least a second commission more. -/
theorem split_buy_never_cheaper (depth a b : Nat) (x : Int) (hd : 0 < depth) :
    buyCost depth (a + b) x + 8 ≤ buyCost depth a x + buyCost depth b (x + a) := by
  have hden : 0 < den depth := by unfold den; omega
  have m := Nat.mul_add depth a b
  have e : buyNum depth (a + b) x = buyNum depth a x + buyNum depth b (x + a) := by
    unfold buyNum
    rw [buyImpact_split]
    omega
  have h := cdiv_add_le (a := buyNum depth a x) (b := buyNum depth b (x + a)) hden
  unfold buyCost
  rw [e]
  omega

/-- Cutting a sale in two at one sitting never brings more than the one order, as long as neither
part sells at a price below nothing. -/
theorem split_sell_never_better (depth a b : Nat) (x : Int) (hd : 0 < depth)
    (ha : sellImpact x a ≤ 9980 * (depth * a)) (hb : sellImpact (x - a) b ≤ 9980 * (depth * b)) :
    sellProceeds depth a x + sellProceeds depth b (x - a) ≤ sellProceeds depth (a + b) x := by
  have hden : 0 < den depth := by unfold den; omega
  have m := Nat.mul_add depth a b
  have e : sellNum depth (a + b) x = sellNum depth a x + sellNum depth b (x - a) := by
    unfold sellNum
    rw [sellImpact_split]
    omega
  have h := div_add_le (a := sellNum depth a x) (b := sellNum depth b (x - a)) hden
  unfold sellProceeds
  rw [e]
  generalize sellNum depth a x / den depth = fa at h ⊢
  generalize sellNum depth b (x - a) / den depth = fb at h ⊢
  generalize (sellNum depth a x + sellNum depth b (x - a)) / den depth = fw at h ⊢
  omega

/-- A sale is at a price above nothing while what the account has sold lately, with this order,
stays under about fifty times the depth. `p` is what it has already sold, in cents. -/
theorem sell_price_never_negative (depth a p : Nat) (h : 2 * p + a ≤ 9980 * depth) :
    sellImpact (-(p : Int)) a ≤ 9980 * (depth * a) := by
  have e1 : ((a : Int) - -(p : Int)).toNat = a + p := by omega
  have e2 : (-(-(p : Int))).toNat = p := by omega
  unfold sellImpact push
  rw [e1, e2]
  have h3 := Nat.mul_le_mul_left a h
  have h4 : (a + p) * (a + p) = a * (2 * p + a) + p * p := by grind
  have h5 : a * (9980 * depth) = 9980 * (depth * a) := by grind
  omega

/-- Buying and selling the same shares at an unchanged price always loses money: at least the two
commissions whenever the sale brings anything at all. -/
theorem round_trip_loses (depth v : Nat) (x : Int) (hd : 0 < depth) :
    sellProceeds depth v (x + v) < buyCost depth v x ∧
    (sellProceeds depth v (x + v) = 0 ∨ sellProceeds depth v (x + v) + 16 ≤ buyCost depth v x) := by
  have hden : 0 < den depth := by unfold den; omega
  have h : sellNum depth v (x + v) / den depth ≤ cdiv (buyNum depth v x) (den depth) :=
    Nat.le_trans (Nat.div_le_div_right (by unfold sellNum buyNum; omega)) (div_le_cdiv hden)
  unfold sellProceeds buyCost
  omega

/-- The same for selling short and buying back. -/
theorem short_round_trip_loses (depth v : Nat) (x : Int) (hd : 0 < depth) :
    sellProceeds depth v x < buyCost depth v (x - v) := by
  have hden : 0 < den depth := by unfold den; omega
  have h : sellNum depth v x / den depth ≤ cdiv (buyNum depth v (x - v)) (den depth) :=
    Nat.le_trans (Nat.div_le_div_right (by unfold sellNum buyNum; omega)) (div_le_cdiv hden)
  unfold sellProceeds buyCost
  omega

/-- Selling straight back what was just bought pays for the spread and the commission, and not a
second time for size. -/
theorem sell_back_costs_no_impact (x : Int) (v : Nat) (hx : 0 ≤ x) : sellImpact (x + v) v = 0 := by
  have h1 : push ((v : Int) - (x + (v : Int))) = 0 := push_nonpos (by omega)
  have h2 : push (-(x + (v : Int))) = 0 := push_nonpos (by omega)
  unfold sellImpact
  rw [h1, h2]

/-- Pressure never works in the account's favour: no buy costs less than the value and the spread. -/
theorem buy_never_under_the_spread (depth v : Nat) (x : Int) (hd : 0 < depth) :
    10020 * (depth * v) ≤ (buyCost depth v x - 8) * den depth := by
  have hden : 0 < den depth := by unfold den; omega
  have h := le_cdiv_mul (a := buyNum depth v x) hden
  have h2 : 10020 * (depth * v) ≤ buyNum depth v x := by unfold buyNum; omega
  unfold buyCost
  rw [Nat.add_sub_cancel]
  omega

/-- A short is not bought back while more than a quarter of its margin is left; and if the cost of
buying back then rises by no more than a quarter of the margin before the next look, the account
gets back exactly what is left. The broker's promise never to ask for more than the margin costs
the broker nothing unless a price jumps further than that in one second of the city's clock. -/
theorem call_comes_before_the_margin_is_gone (m e c0 c1 : Nat)
    (h0 : ¬ called m e c0) (jump : 4 * c1 ≤ 4 * c0 + m) :
    (coverBack m e c1 : Int) = shortLeft m e c1 := by
  unfold called shortLeft at h0
  unfold coverBack shortLeft
  omega

/-- Part of a holding never carries more than the whole holding cost, so the cost left behind is
never below nothing, and the last sale carries all that is left. -/
theorem basis_never_exceeds_cost (cost n held : Nat) (hn : n ≤ held) (hh : 0 < held) :
    basis cost n held ≤ cost := by
  unfold basis rdiv
  have h1 := Nat.mul_le_mul_left cost hn
  have h2 : (cost + 1) * (2 * held) = 2 * (cost * held) + 2 * held := by grind
  have h3 : (2 * (cost * n) + held) / (2 * held) < cost + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  omega

/-! ## The mood -/

/-- A company's own mood is four waves and the market's is three, each between -1 and 1 (here in
thousandths). Added up they can carry a log price no further than 0.116 of its `vol` and 0.072 of
its `beta`. -/
theorem mood_is_bounded (w1 w2 w3 w4 m1 m2 m3 : Int)
    (h1 : -1000 ≤ w1 ∧ w1 ≤ 1000) (h2 : -1000 ≤ w2 ∧ w2 ≤ 1000) (h3 : -1000 ≤ w3 ∧ w3 ≤ 1000)
    (h4 : -1000 ≤ w4 ∧ w4 ≤ 1000) (h5 : -1000 ≤ m1 ∧ m1 ≤ 1000) (h6 : -1000 ≤ m2 ∧ m2 ≤ 1000)
    (h7 : -1000 ≤ m3 ∧ m3 ≤ 1000) :
    -116000 ≤ 12 * w1 + 20 * w2 + 34 * w3 + 50 * w4 ∧ 12 * w1 + 20 * w2 + 34 * w3 + 50 * w4 ≤ 116000 ∧
    -72000 ≤ 12 * m1 + 24 * m2 + 36 * m3 ∧ 12 * m1 + 24 * m2 + 36 * m3 ≤ 72000 := by
  omega

/-! ## The bank -/

/-- Cashing a certificate early gives back less than was put in, by at least $10. -/
theorem breaking_a_certificate_loses (amount : Nat) (h : 500 ≤ amount) :
    amount - breakFee amount + 10 ≤ amount := by
  unfold breakFee cdiv
  omega

/-- Every certificate pays something. -/
theorem every_certificate_pays (amount : Nat) (h : 500 ≤ amount) :
    0 < certInterest amount 10 3 ∧ certInterest amount 10 3 ≤ certInterest amount 14 7 ∧
    certInterest amount 14 7 ≤ certInterest amount 18 14 := by
  unfold certInterest
  omega

/-- Borrowing to buy a certificate loses money, for every amount and every term: the loan's
interest over the term is more than the certificate pays. -/
theorem loan_dearer_than_any_certificate (a : Nat) (h : 0 < a) :
    certInterest a 10 3 < 3 * loanInterest a ∧ certInterest a 14 7 < 7 * loanInterest a ∧
    certInterest a 18 14 < 14 * loanInterest a := by
  unfold certInterest loanInterest cdiv
  omega

/-- A certificate beats the passbook over its own term even with the passbook's interest
compounded every morning: 1.0005 to the power of the days is less than one plus the certificate's
rate times the days. -/
theorem certificates_beat_the_passbook :
    10005 ^ 3 < 10030 * 10000 ^ 2 ∧ 10005 ^ 7 < 10098 * 10000 ^ 6 ∧ 10005 ^ 14 < 10252 * 10000 ^ 13 := by
  decide

/-- The bank lends between $2,500 and $30,000. -/
theorem loan_limit_bounds (deeds : Nat) : 2500 ≤ loanLimit deeds ∧ loanLimit deeds ≤ 30000 := by
  unfold loanLimit
  omega

/-- More deeds never lower it. -/
theorem loan_limit_grows (d1 d2 : Nat) (h : d1 ≤ d2) : loanLimit d1 ≤ loanLimit d2 := by
  unfold loanLimit
  omega

/-! ## The Small Business Desk -/

/-- Handing a unit back the moment it is bought loses 8% of its price. -/
theorem handing_back_loses_eight_percent (p : Placement) (c : Nat) :
    unitExit p c * 100 ≤ unitPrice p c * 92 := by
  unfold unitExit
  omega

/-- For every business and every condition from 0 to 1.30: a unit never fetches more than it does
on an ordinary day, never costs less than on the worst day or more than par, and always fetches
less than it costs. -/
theorem units_are_priced_within_bounds :
    ∀ p ∈ placements, ∀ c ∈ List.range 131,
      unitExit p c ≤ unitExit p 100 ∧ unitPrice p 0 ≤ unitPrice p c ∧ unitPrice p c ≤ p.par ∧
      unitExit p c < unitPrice p c := by
  decide +kernel

/-- So buying on the worst day and handing back on the best makes at most 15%. -/
theorem buying_the_dip_is_bounded :
    ∀ p ∈ placements, unitExit p 100 * 100 ≤ unitPrice p 0 * 115 := by
  decide

/-- On an ordinary day every business pays more than the loan's interest on the price of its unit.
Borrowing to become a partner carries itself; what it risks is the 8% and a bad week. -/
theorem an_ordinary_day_outpays_the_loan :
    ∀ p ∈ placements, unitPrice p 100 * 45 < unitPays p 100 * 10000 := by
  decide

/-! ## The news -/

/-- The same news again moves a company less each time, for every size of move on the tape. -/
theorem same_news_again_moves_less :
    ∀ k ∈ [40, 140, 250, 560, 900], ∀ r ∈ List.range 40,
      repeatK k (r + 1) ≤ repeatK k r ∧ (0 < r → repeatK k r < k) := by
  decide +kernel

end Vesper
