import Rule30.CompassTritMoment

/-!
The number of divisions through any prefix of an orbit is the
increase in the mismatch count. The quadratic bound controls this
count on the full infinite sequence, with no assumption on initial
padding.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (label target mismatch mass blank)

theorem changedPrefix {n : Nat} (v : valid n) (b : Nat) (h : target n<b) :
    weight (step n) b=weight n b+1 ∧
    Sweep.count (step n) b=Sweep.count n b+(decide (target n=0)).toNat := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases p : target n=b
    · rw [←p];exact changed v
    have q := ih (by omega)
    have a : mismatch (step n) b=mismatch n b := by
      rw [Sweep.alters,decide_eq_false (by omega),decide_eq_false (by omega)];simp
    rw [weight,weight,Sweep.count,Sweep.count,a,q.1,q.2]
    omega

theorem growth {n : Nat} (v : valid n) :
    moment (step n)=moment n+1 ∧ mass (step n)=mass n+(decide (target n=0)).toNat := by
  let b := n.log2+1
  have h : blank n b := fun i hi => Watched.short _ _ (by unfold b at hi;omega)
  have u : blank n (b+1) := fun i hi => h i (by omega)
  rw [measured u,measured (Sweep.rises h),Sweep.measured u,Sweep.measured (Sweep.rises h)]
  exact changedPrefix v _ (Nat.lt_succ_of_le (Sweep.bound h))

theorem forever {n : Nat} (h : valid n) (m : Nat) :
    valid (label n m) ∧ moment (label n m)=moment n+m := by
  induction m with
  | zero => exact ⟨h,rfl⟩
  | succ m ih =>
    rw [Sweep.succ]
    exact ⟨(transition ih.1).1,by rw [(growth ih.1).1,ih.2,Nat.add_assoc]⟩

theorem density {n : Nat} (h : valid n) (m : Nat) :
    mass (label n m)*(mass (label n m)+1)≤2*(moment n+m) := by
  rw [←(forever h m).2]
  exact quadratic _

theorem divisionCount {n : Nat} (h : valid n) {t s : Nat} (u : s<t)
    (e : target (label n s)=0) : mass n<mass (label n t) := by
  have f := (growth (forever h s).1).2
  rw [decide_eq_true e,Bool.toNat_true] at f
  have z := Sweep.monotone (label n (s+1)) (t-(s+1))
  rw [←Sweep.plus,Nat.add_sub_of_le u] at z
  rw [Sweep.succ] at z
  have a := Sweep.monotone n s
  unfold step at f
  omega

end Rule30.Rotor.Front.Pair.Compass.Trit
