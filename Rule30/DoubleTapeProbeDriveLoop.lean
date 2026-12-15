import Rule30.DoubleTapeProbeDrivePin

/-! Iteration of the direction pin and its unedited specialization.
In alternating mode an uninterrupted clock executes an add and its
inverse on the same register, switching direction at each visit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler
set_option Elab.async false

def after (b : Bool) (d : Digit) (n : Nat) : Digit :=
  ⟨(d.val+n*(if b then 1 else 7))%8,by omega⟩

def stamp (x : Row) (m : Mode) (n : Nat) := frame x (period m*n)
def command (x : Row) (m : Mode) (v : Bool) := frame (request x v) (period m)
def drive (x : Row) (m : Mode) : List Bool → Row
  | [] => x
  | v::vs => drive (command x m v) m vs
def result (d : Digit) : List Bool → Digit
  | [] => d
  | v::vs => result (move v d) vs

variable {x : Row} {m : Mode} {b : Bool} {d : Digit}

theorem move.inverse (b : Bool) (d : Digit) : move (!b) (move b d)=d := by
  decide +revert +kernel

theorem after.next (b : Bool) (d : Digit) (n : Nat) :
    after b d (n+1)=move b (after b d n) := by
  apply Fin.ext
  simp only [after,move,Nat.succ_mul,←Nat.add_assoc,Nat.mod_add_mod]

theorem after.zero (b : Bool) (d : Digit) : after b d 0=d := by
  apply Fin.ext
  simp [after,Nat.mod_eq_of_lt d.isLt]

theorem Ready.command (a : Ready x m b d) (v : Bool) :
    Ready (Octet.command x m v) m (direction m v) (move v d) :=
  (a.select v).step

theorem Ready.drive (a : Ready x m b d) (vs : List Bool) :
    ∃ v, Ready (Octet.drive x m vs) m v (result d vs) := by
  induction vs generalizing x b d with
  | nil => exact ⟨b,a⟩
  | cons v vs ih => exact ih (a.command v)

theorem Ready.successive (a : Ready x m b d) (p : m≠alternate) (n : Nat) :
    Ready (stamp x m n) m b (after b d n) := by
  induction n with
  | zero =>
    rw [stamp,Nat.mul_zero,Ruler.origin,after.zero]
    exact a
  | succ n ih =>
    have h := ih.step
    rw [direction,if_neg p] at h
    rw [stamp,Nat.mul_succ,Ruler.add,after.next]
    exact h

theorem Ready.back (a : Ready x alternate b d) (n : Nat) :
    Ready (stamp x alternate (2*n)) alternate b d ∧
    Ready (stamp x alternate (2*n+1)) alternate (!b) (move b d) := by
  have even : Ready (stamp x alternate (2*n)) alternate b d := by
    induction n with
    | zero =>
      rw [stamp,Nat.mul_zero,Ruler.origin]
      exact a
    | succ n ih =>
      have h := ih.step.step
      simp only [direction,if_true,Bool.not_not,move.inverse] at h
      rw [stamp,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Ruler.add,Ruler.add]
      exact h
  refine ⟨even,?_⟩
  rw [stamp,Nat.mul_succ,Ruler.add]
  exact even.step

theorem Ready.measure (a : Ready x m b d) :
    let v := frame x 1
    read v m=d.val ∧
    (view (frame x 3) 0).value=(move b d).val%4 ∧
    (view (frame x 3) 0).value=(view (frame x (period m+1)) 0).value := by
  rw [show frame x 3=frame (frame x 1) 2 from Ruler.add x 1 2,
      Nat.add_comm (period m),Ruler.add x 1]
  exact ⟨a.start.layout.2.2.2.1,a.start.early⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
