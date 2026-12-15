import Rule30.CompassQueueBinaryClock

/-! A rightmost discrepancy strictly between adjacent taps.
An edited observation can agree with an earlier clock band up
to all the taps before this discrepancy. The intervening cell
precludes every deeper parse, whatever the proposed tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary
open Pulse (Word)
open Fast (Clock)

variable {c : Clock} {x : Row} {n m r k q : Nat} {i : Int} {v : Word}

private theorem ordered (h : ∀ j<r,c.row (n+m) (c.tap j)=c.row n (c.tap j)) :
    (n+m)%2^r=n%2^r := by
  by_cases z : m=0
  · rw [z,Nat.add_zero]
  let a := Gray.index (m-1)
  obtain ⟨s,e⟩ := Gray.boundary (m-1)
  have b : 2^a*(2*s+1)=m := by rw [←e,Nat.sub_add_cancel (by omega)]
  by_cases p : a<r
  · have u := h a p
    rw [←b,c.stride,decide_eq_true (by omega),Bool.xor_true] at u
    simp at u
  obtain ⟨d,g⟩ : 2^r ∣ m := by
    rw [←b]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  rw [g,Nat.add_mul_mod_self_left]

theorem same_taps (h : ∀ j<r,c.row n (c.tap j)=c.row m (c.tap j)) :
    n%2^r=m%2^r := by
  rcases Nat.le_total m n with l|l
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ordered h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (ordered (c:=c) (n:=n) (m:=d) (r:=r) (fun j p => (h j p).symm)).symm

def Broken (c : Clock) (x : Row) (n r : Nat) (i : Int) :=
  Rightmost x (c.row n) i ∧ c.tap (r+1)<i ∧ i<c.tap r

theorem shallow (h : Broken c x n r i) (p : parse c m x k v=true) :
    bits c m k v≤r := by
  apply Classical.byContradiction
  intro a
  let u := c.offset (age k v) (bits c m k v)
  have b : ∀ j>c.tap (bits c m k v),j≤c.d → x j=c.row u j := (c.band ..).mp p
  have l : c.tap (bits c m k v)<i := by
    rcases Nat.eq_or_lt_of_le (show r+1≤bits c m k v by omega) with g|g
    · rw [←g];exact h.2.1
    exact Int.lt_trans (c.decreasing g) h.2.1
  have d : ∀ j<r+1,c.row n (c.tap j)=c.row u (c.tap j) := by
    intro j e
    have f : i<c.tap j := by
      rcases Nat.eq_or_lt_of_le (show j≤r by omega) with y|y
      · rw [y];exact h.2.2
      exact Int.lt_trans h.2.2 (c.decreasing y)
    exact (h.1.2 _ f).symm.trans (b _ (by omega) (by unfold Clock.tap;omega))
  have v : i≤c.d := Int.le_trans (Int.le_of_lt h.2.2) (by unfold Clock.tap;omega)
  have f := (c.residue ..).mpr (same_taps d)
  exact h.1.1 ((b i l v).trans ((c.band ..).mp f i h.2.1 v).symm)

theorem reject (h : Broken c x n r i) (b : 2^q∣c.E+n)
    (l : r<q+(capacity c m q+3)) (k : Nat) (v : Word) :
    parse c m x k v≠true := by
  intro p
  have y := shallow h p
  have w : k<q := by
    apply Classical.byContradiction
    intro d
    have f := Nat.mul_le_mul_right (m-1) (show q≤k by omega)
    unfold bits capacity at y
    unfold capacity at l
    omega
  have f : parse c m (c.row n) k v=true := by
    rw [parse,Clock.check,c.band]
    intro j e a
    have u : c.tap r≤c.tap (bits c m k v) := by
      rcases Nat.eq_or_lt_of_le y with t|t
      · rw [t];exact Int.le_refl _
      exact Int.le_of_lt (c.decreasing t)
    have z := h.2.2
    exact (h.1.2 _ (by omega)).symm.trans ((c.band ..).mp p j e a)
  rw [parse,c.test] at f
  have g := congrArg (fun a : Nat => a%2^(k+1)) f
  have t : 2^(k+1)∣2^bits c m k v := Nat.pow_dvd_pow 2 (by unfold bits;omega)
  dsimp only at g
  rw [Nat.mod_mod_of_dvd _ t,Nat.mod_mod_of_dvd _ t,digit,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 w) b)] at g
  exact (Nat.ne_of_gt (Nat.two_pow_pos k)) g.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary
