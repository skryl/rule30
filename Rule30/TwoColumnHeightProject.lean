import Rule30.TwoColumnHeightClock

/-!
Two ways to discharge the monotonicity condition. Y may never grow,
or it may grow without ever being tested. In the latter case replace
its increments by unconditional jumps implemented as tests. This
projection preserves the program counter and X at every step.
-/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table State)
variable {m : Nat} {p : Table m} {s : State m} {h b : Nat}

def noRaise (p : Table m) := ∀ q i, p q≠.incY i
def noTest (p : Table m) := ∀ q i j, p q≠.decY i j
def simple (p : Table m) := noRaise p ∨ noTest p

theorem decreasing (g : noRaise p) (s : State m) (h : Nat) : downhill p s h := by
  intro i j l _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc,last]
    apply Nat.le_trans _ (ih (by omega) (by omega))
    generalize stateAt p s (i+k)=v
    cases d : p v.pc with
    | incY t => exact False.elim (g _ _ d)
    | _ => simp [step,d] <;> split <;> simp

def erase (p : Table m) : Table m := fun q =>
  match p q with
  | .incY i => .decY i i
  | a => a

def project (s : State m) : State m := ⟨s.pc,s.x,0⟩

theorem monotone (p : Table m) : noRaise (erase p) := by
  intro q i
  cases e : p q <;> simp [erase,e]

theorem projection (g : noTest p) (s : State m) :
    step (erase p) (project s)=project (step p s) := by
  cases e : p s.pc with
  | decY i j => exact False.elim (g _ _ _ e)
  | _ => simp [erase,step,e,project] <;> split <;> rfl

theorem projected (g : noTest p) (s : State m) (t : Nat) :
    stateAt (erase p) (project s) t=project (stateAt p s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [last,last p s,ih,projection g]

theorem preserved (g : noTest p) (a : First.atStep p s h) :
    First.atStep (erase p) (project s) h := by
  have v (i : Nat) :
      stopped (erase p) (stateAt (erase p) (project s) i) ↔ stopped p (stateAt p s i) := by
    rw [projected g]
    cases e : p (stateAt p s i).pc <;> simp [stopped,erase,project,e]
  exact ⟨(v _).mpr a.1,fun i l w => a.2 i l ((v _).mp w)⟩

def stages (m b : Nat) := (m+1)*((2*(m+1)+2)*b)

theorem uniform (a : First.atStep p s h) (v : covers s b) (d : downhill p s h) :
    h<stages m b := by
  have l := clock a d
  refine Nat.lt_of_lt_of_le l (Nat.mul_le_mul_left _ ?_)
  have t := Nat.mul_le_mul_left (2*(m+1)+1) (show s.y+1≤b from v.2)
  rw [Nat.mul_add,Nat.mul_one] at t
  unfold credit
  rw [show 2*(m+1)+2=2*(m+1)+1+1 by omega,Nat.add_mul (2*(m+1)+1) 1 b,Nat.one_mul]
  have := v.1
  omega

theorem early (g : simple p) (v : covers s b) (a : First.atStep p s h) : h<stages m b := by
  rcases g with u|u
  · exact uniform a v (decreasing u s h)
  exact uniform (preserved u a) ⟨v.1,Nat.lt_of_le_of_lt (Nat.zero_le _) v.2⟩
    (decreasing (monotone p) _ h)

end Rule30.Two.Column.Path.Height
