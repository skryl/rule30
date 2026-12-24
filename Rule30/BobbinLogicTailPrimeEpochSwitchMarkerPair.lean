import Rule30.BobbinLogicTailPrimeEpochSwitchMarker

/-! Two successive writes at literal, independently variable destinations.
Neither the input control nor its evolved value enters the padding bits. -/

namespace Rule30.WriteChain.Marker

def gate (c x y : Bool) : Bool := y ^^ (c && !x)

/-- Ten bits immediately west of the first destination. -/
def bridge : Bool → Bool → Nat
  | false, false => 0
  | false, true => 325
  | true, false => 731
  | true, true => 438

/-- Three bits immediately west of the second destination. -/
def closure (x y a b : Bool) : Nat :=
  match x, y, a, b with
  | false, false, false, false => 0
  | false, false, false, true => 5
  | false, false, true, false => 7
  | false, false, true, true => 6
  | false, true, false, false => 5
  | false, true, false, true => 0
  | false, true, true, false => 7
  | false, true, true, true => 0
  | true, false, false, false => 5
  | true, false, false, true => 6
  | true, false, true, false => 3
  | true, false, true, true => 0
  | true, true, false, false => 7
  | true, true, false, true => 0
  | true, true, true, false => 5
  | true, true, true, true => 6

def pair (c x y a b : Bool) : Nat :=
  12 + c.toNat + (x.toNat <<< 7) + (y.toNat <<< 8) +
    (bridge x y <<< 9) + (a.toNat <<< 19) + (b.toNat <<< 20) +
    (closure x y a b <<< 21)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem operands : ∀ c x y a b : Bool,
    let w := (pair c x y a b).testBit
    Marked w c ∧ w 7 = x ∧ w 8 = y ∧ w 19 = a ∧ w 20 = b := by
  decide +kernel

theorem independent : ∀ c x y a b : Bool, pair c x y a b = pair false x y a b + c.toNat ∧
    pair c x y a b / 2 = pair false x y a b / 2 := by
  decide +kernel

private theorem trace : ∀ c x y a b : Bool,
    let f := gate c x y
    let v := fun t => (grow (pair c x y a b) t).testBit
    Marked (v 4) f ∧ Marked (v 5) (!f) ∧ Marked (v 6) f ∧
      Marked (v 7) (!f) ∧ Marked (v 10) (gate f a b) := by
  decide +kernel

theorem restored (outer : Row) (p : Int) (n t : Nat) (c : Bool)
    (ht : t ≤ 10) (h : Marked (grow n t).testBit c) :
    Marked (slice (install outer p 24 n) p t) c := by
  unfold Marked
  rw [replay _ _ _ _ _ 0 (by omega),replay _ _ _ _ _ 1 (by omega),
    replay _ _ _ _ _ 2 (by omega),replay _ _ _ _ _ 3 (by omega)]
  exact h

/-- All five input bits are literal cells. The value at the first
destination feeds the second conditional write, in a single Rule 30 run. -/
theorem twoWrites (outer : Row) (p : Int) (c x y a b : Bool) :
    let r := install outer p 24 (pair c x y a b)
    let s := slice r p
    let f := gate c x y
    Marked (s 0) c ∧ s 0 7 = x ∧ s 0 8 = y ∧ s 0 19 = a ∧ s 0 20 = b ∧
      Marked (s 4) f ∧ Marked (s 5) (!f) ∧ Marked (s 6) f ∧
      Marked (s 7) (!f) ∧ Marked (s 10) (gate f a b) := by
  obtain ⟨h,hx,hy,ha,hb⟩ := operands c x y a b
  obtain ⟨d,e,f,g,k⟩ := trace c x y a b
  refine ⟨restored outer p _ 0 c (by decide) h,?_,?_,?_,?_,
    restored outer p _ 4 _ (by decide) d,restored outer p _ 5 _ (by decide) e,
    restored outer p _ 6 _ (by decide) f,restored outer p _ 7 _ (by decide) g,
    restored outer p _ 10 _ (by decide) k⟩
  · exact (loaded outer p 24 _ 7 (by decide)).trans hx
  · exact (loaded outer p 24 _ 8 (by decide)).trans hy
  · exact (loaded outer p 24 _ 19 (by decide)).trans ha
  · exact (loaded outer p 24 _ 20 (by decide)).trans hb

end Rule30.WriteChain.Marker
