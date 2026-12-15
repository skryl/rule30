import Rule30.ForwardLoomPhaseReader

/-! A tap intervention at a genuine launch prevents any parse
with head one. This test uses the actual moving cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
open Pulse (Word)
open Flare.Key (digits)

variable {c : Clock} {x : Row} {w v : Word} {n i j k : Nat}

private theorem smaller (p : c.parse x i v=true) (l : k≤precision i v)
    (e : ∀ r>c.tap k,x r=c.row n r) :
    (c.E+n)%2^k=launch i v%2^k := by
  let z := c.offset (launch i v) (precision i v)
  have g : n%2^k=z%2^k := by
    rw [←c.residue,c.band]
    intro r hr a
    rw [←e _ hr]
    refine (c.band ..).mp p r ?_ a
    rcases Nat.lt_or_eq_of_le l with t|t
    · have := c.decreasing t
      omega
    rw [←t];exact hr
  have d := c.offset_age (launch i v) (precision i v)
  have f : 2^k∣2^(precision i v) := Nat.pow_dvd_pow _ l
  rw [←Nat.add_mod_mod,g,Nat.add_mod_mod]
  unfold z
  rw [d]
  obtain ⟨s,h⟩ := f
  rw [h,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem agree (p : c.parse x j (true::v)=true)
    (h : c.E+n=launch j (true::w)) :
    x (c.tap (j+1))=c.row n (c.tap (j+1)) := by
  let z := c.offset (launch j (true::v)) (precision j (true::v))
  have a := (c.band ..).mp p (c.tap (j+1))
    (c.decreasing (by unfold precision;omega : j+1<precision j (true::v))) (by unfold tap;omega)
  have l : 2^(j+2)∣2^(precision j (true::v)) :=
    Nat.pow_dvd_pow _ (by unfold precision;omega)
  obtain ⟨u,e⟩ := l
  have b : (c.E+z)%2^(j+2)=(c.E+n)%2^(j+2) := by
    unfold z
    rw [c.offset_age,h,e,Nat.mul_assoc,Nat.add_mul_mod_self_left,digits,digits]
    rfl
  have d := ForwardLoom.History.cancel (Nat.two_pow_pos _) b
  exact a.trans ((c.band ..).mp ((c.residue ..).mpr d) _
    (c.decrease _) (by unfold tap;omega))

theorem erased (h : c.E+n=launch j (true::w))
    (q : Rightmost x (c.row n) (c.tap (j+1))) (i : Nat) (v : Word) :
    c.parse x i (true::v)=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  rcases Nat.lt_trichotomy i j with l|l|l
  · have a := smaller (n:=n) (k:=i+1) p (by unfold precision;omega) (fun r hr =>
      q.2 r (by have g := c.decreasing (by omega : i+1<j+1);omega))
    have f : 2^(i+1) ∣ launch j (true::w) :=
      Nat.dvd_trans (Nat.pow_dvd_pow _ l) (aligned ..)
    rw [h,digit,Nat.mod_eq_zero_of_dvd f] at a
    exact (Nat.ne_of_gt (Nat.two_pow_pos _)) a.symm
  · subst i
    exact q.1 (agree p h)
  have a := smaller (n:=n) (k:=j+1) p (by unfold precision;omega) q.2
  have f : 2^(j+1) ∣ launch i (true::v) :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ l) (aligned ..)
  rw [h,digit,Nat.mod_eq_zero_of_dvd f] at a
  exact (Nat.ne_of_gt (Nat.two_pow_pos _)) a

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
