import Rule30.BobbinLoopDrain

/-!
The unedited source reaches the same test again, on a new Y
printed by Z and then reprinted by Y. No supply of turns is
specified in the input. Every completed cycle adds one record.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word line)
open Orbit (At bank size letter stride)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def tick (r : Nat) : Nat → Nat
  | 0 => 4
  | k+1 => tick r k+stride (size (r+1) (k+1))

variable (r k : Nat)

theorem present : test r false=bank (r+1) P := by
  rw [test,bank,bank,copies.back,List.append_assoc]
  rfl

theorem live : At (input r false) (tick r k) 4
    (bank (size (r+1) (k+1)) (letter (k+1))) := by
  induction k with
  | zero =>
    have a := begin r false
    rw [present] at a
    exact a
  | succ k ih =>
    have h := ih.pass (Orbit.rotate (r+1) (k+1))
    rw [Orbit.count _ (Orbit.length (k+1))] at h
    exact h

theorem late : k+4≤tick r k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [tick,stride];omega

theorem testAt : At (input r false) (tick r (3*k)) 4 (test (r+k) false) := by
  rw [present]
  have h := live r (3*k)
  rw [show size (r+1) (3*k+1)=r+k+1 by unfold size;omega,
    show letter (3*k+1)=P by simp [letter,show (3*k+1)%3=1 by omega]] at h
  exact h

theorem birth : At (input r false) (tick r (3*k+1)) 4 (bank (r+k+1) Z) ∧
    At (input r false) (tick r (3*k+2)) 4 (bank (r+k+1) (Y++X)) ∧
    At (input r false) (tick r (3*(k+1))) 4 (bank (r+k+1) (Y++P)) := by
  have a := live r (3*k+1)
  have b := live r (3*k+2)
  have c := testAt r (k+1)
  rw [show size (r+1) (3*k+1+1)=r+k+1 by unfold size;omega,
    show letter (3*k+1+1)=Z by simp [letter,show (3*k+1+1)%3=2 by omega]] at a
  rw [show size (r+1) (3*k+2+1)=r+k+1+1 by unfold size;omega,
    show letter (3*k+2+1)=X by simp [letter,show (3*k+2+1)%3=0 by omega],
    bank,copies.back,List.append_assoc] at b
  rw [←Nat.add_assoc] at c
  exact ⟨a,b,c⟩

theorem branch (b : Bool) (t : Nat) :
    line source (input r b) t=[] ↔ b=true ∧ 4+cost r≤t := by
  cases b
  · simp only [Bool.false_eq_true,false_and,iff_false]
    intro h
    have a := late r t
    have q := Bobbin.blank _ _ (tick r t-t) h
    rw [Nat.add_sub_of_le (by omega),(live r t).2] at q
    have w := congrArg List.length q
    rw [Orbit.count _ (Orbit.length _),List.length_nil,stride] at w
    omega
  simpa using exhausts r (begin r true) t

end Rule30.ForwardLoom.Bobbin.Loop
