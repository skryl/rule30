import Rule30.CompassQueueFourClock

/-! Any successful parse must agree with every shorter residue
test. In particular all marked parses for phase zero of a two-rule
program can be rejected using only three conflicting samples. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Four
open Pulse (Word)
open Fast (Clock)

variable {c : Clock} {x : Row} {n k r : Nat} {v : Word}

theorem restrict (p : parse c x k v=true) (a : r≤bits k v)
    (h : (c.E+n)%2^r=age k v%2^r) :
    ∀ i>c.tap r,i≤c.d → x i=c.row n i := by
  let m := c.offset (age k v) (bits k v)
  have z : ∀ i>c.tap (bits k v),i≤c.d → x i=c.row m i := (c.band ..).mp p
  have f : (c.E+m)%2^r=age k v%2^r := by
    rw [show m=c.offset (age k v) (bits k v) by rfl,c.offset_age]
    obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
    rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have q : c.matchesAt (c.row m) (c.row n) r=true := by
    apply (c.residue ..).mpr
    have g := f.trans h.symm
    have u := Nat.mod_add_div (c.E+m) (2^r)
    have y := Nat.mod_add_div (c.E+n) (2^r)
    rw [g] at u
    have d : m+2^r*((c.E+n)/2^r)=n+2^r*((c.E+m)/2^r) := by omega
    rw [←Nat.add_mul_mod_self_left m (2^r) ((c.E+n)/2^r),d,Nat.add_mul_mod_self_left]
  intro i e b
  have w : c.tap (bits k v)≤c.tap r := by
    rcases Nat.eq_or_lt_of_le a with l|l
    · simp [l]
    exact Int.le_of_lt (c.decreasing l)
  exact (z i (by omega) b).trans ((c.band ..).mp q i e b)

def Conflict (c : Clock) (x : Row) (r u : Nat) :=
  ∃ n i,(c.E+n)%2^r=u ∧ c.tap r<i ∧ i≤c.d ∧ x i≠c.row n i

theorem reject (a : Conflict c x 2 3) (b : Conflict c x 6 48) (g : Conflict c x 6 0) :
    ¬Mark c 2 0 x := by
  rintro ⟨j,w,y,p⟩
  rcases (show j=0 ∨ j=2 ∨ 3≤j by omega) with l|l|l
  · subst j
    obtain ⟨m,i,h,s,t,u⟩ := a
    apply u
    apply restrict p (r:=2) (by unfold bits;omega) _ i s t
    rw [h,show 2^2=4^(0+1) by decide,digit]
    rfl
  · subst j
    obtain ⟨m,i,h,s,t,u⟩ := b
    apply u
    apply restrict p (r:=6) (by unfold bits;omega) _ i s t
    rw [h,show 2^6=4^(2+1) by decide,digit]
    rfl
  obtain ⟨m,i,h,s,t,u⟩ := g
  apply u
  apply restrict p (r:=6) (by unfold bits;omega) _ i s t
  rw [h,show 2^6=4^3 by decide,Nat.mod_eq_zero_of_dvd (aligned l _)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Four
