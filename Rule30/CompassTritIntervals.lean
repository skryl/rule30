import Rule30.CompassTritGrowth

/-!
Every valid orbit has arbitrarily long intervals of consecutive
increments, including after any prescribed number of commands.
Otherwise each fixed-size block would raise the count by one and
eventually violate the quadratic bound.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (label target mass)

def free (n len : Nat) := ∀ i<len, 0<target (label n i)

theorem sparse {n : Nat} (h : valid n) (len : Nat) :
    ∃ a, free (label n a) len := by
  by_cases w : ∃ a, free (label n a) len
  · exact w
  have bump (a : Nat) : mass (label n a)<mass (label n (a+len)) := by
    have f : ¬free (label n a) len := fun p => w ⟨a,p⟩
    rw [Sweep.plus]
    apply Classical.byContradiction
    intro r
    apply f
    intro s p
    by_cases e : target (label (label n a) s)=0
    · exact False.elim (r (divisionCount (forever h a).1 p e))
    omega
  have many (t : Nat) : t≤mass (label n (t*len)) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have := bump (t*len)
      rw [Nat.succ_mul]
      omega
  let t := 2*len+2*moment n+1
  have p : 0<t := by unfold t;omega
  have a := Nat.le_trans (Nat.mul_le_mul (many t) (Nat.succ_le_succ (many t)))
    (density h (t*len))
  have b := Nat.le_mul_of_pos_left (2*moment n+2) p
  change t*(t+1)≤_ at a
  rw [show t+1=2*len+(2*moment n+2) by unfold t;omega,Nat.mul_add t,
    Nat.mul_left_comm t 2 len] at a
  omega

theorem recurring {n : Nat} (h : valid n) (limit len : Nat) :
    ∃ a, limit<a ∧ free (label n a) len := by
  obtain ⟨m,p⟩ := sparse (forever h (limit+1)).1 len
  exact ⟨limit+1+m,by omega,by rw [Sweep.plus];exact p⟩

theorem addsUp {n len : Nat} (v : valid n) (w : free n len) {m : Nat} (p : m≤len) :
    code (label n m)=code n+m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Sweep.succ,(increment (forever v m).1 (w m p)).2,ih (by omega),Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.Trit
