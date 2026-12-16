import Rule30.CouplerTideSource

/-! The one written at phase zero is consumed at the other
phase only on the finite execution. Its generated last zero
reaches the head and empties the tape. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

variable (n : Nat)

theorem finite :
    source n true (high n+1)=head0 [false,false] ∧
    source n true (last n)=head1 [false] ∧
    source n true (finish n)=head0 [] := by
  rw [last,finish,step n true (high n+2),step n true (high n+1),step n true (high n),(generated n).1]
  exact ⟨rfl,rfl,rfl⟩

theorem initialPair :
    source n false (high n+1)=head0 [true,false] ∧
    source n false (last n)=head1 [false,true,false] := by
  rw [last,step n false (high n+1),step n false (high n),(generated n).2]
  exact ⟨rfl,rfl⟩

theorem loop (i : Nat) :
    source n false (high n+1+2*i)=head0 [true,false] ∧
    source n false (high n+1+2*i+1)=head1 [false,true,false] := by
  induction i with
  | zero => exact initialPair n
  | succ i ih =>
    rw [show high n+1+2*(i+1)=high n+1+2*i+1+1 by omega,
      step n false (high n+1+2*i+1+1),step n false (high n+1+2*i+1),ih.2]
    exact ⟨rfl,rfl⟩

theorem persists (b : Bool) {i j : Nat} (h : halted (source n b i)) (l : i≤j) :
    halted (source n b j) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [←Nat.add_assoc,step,next,show (source n b (i+t)).tape=[] from ih];exact ih

theorem productive (j : Nat) : ¬halted (source n false j) := by
  intro e
  have f := persists n false e (show j≤high n+1+2*j by omega)
  rw [halted,(loop n j).1] at f
  contradiction

theorem halting (b : Bool) (i : Nat) :
    halted (source n b i) ↔ b=true ∧ finish n≤i := by
  cases b
  · exact iff_of_false (productive n i) (by simp)
  constructor
  · intro h
    refine ⟨rfl,?_⟩
    apply Nat.le_of_not_gt
    intro l
    have z := persists n true h (show i≤last n by unfold last;unfold finish at l;omega)
    rw [halted,(finite n).2.1] at z
    contradiction
  rintro ⟨_,g⟩
  apply persists n true _ g
  rw [(finite n).2.2];rfl

theorem available (b : Bool) (i : Nat) (h : b=true → i≤finish n) :
    live program (tape n b) i := by
  intro j u e
  obtain ⟨g,l⟩ := (halting n b j).mp e
  exact Nat.not_lt_of_ge (Nat.le_trans (h g) l) u

def ends (n : Nat) (b : Bool) := Halts next halted (initial program (tape n b))

theorem choice (b : Bool) : ends n b ↔ b=true := by
  constructor
  · rintro ⟨i,h⟩
    exact ((halting n b i).mp h).1
  intro h
  exact ⟨finish n,(halting n b _).mpr ⟨h,Nat.le_refl _⟩⟩

end Rule30.Coupler.Tide
