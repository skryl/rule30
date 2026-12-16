import Rule30.TrackLyricInterval

/-! Characterize eventual singleton behavior on the emitted interval.
The positive case reaches the literal one-zero state. With no missing
copies there is a two-sweep cycle and every state stays nonsingleton. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave (State Machine)
set_option Elab.async false
set_option maxHeartbeats 1000000

def terminal (s : State) := ∃k,step.state s k=(false,[false])

theorem reaches (s : State) (k : Nat) (h : terminal (step.state s k)) : terminal s := by
  obtain ⟨j,a⟩ := h
  exact ⟨k+j,by rw [Machine.advance,a]⟩

theorem next {p : Bool} {w : Word} {y : State}
    (e : turn p w=y) (h : terminal y) : terminal (p,w) := by
  apply reaches _ 1
  change terminal (turn p w)
  rwa [e]

theorem zeros (p : Bool) (n : Nat) (l : 0<n) : terminal (p,Z n) :=
  Latch.converge payload p _ l

theorem clearedTwo (a n : Nat) (l : 0<n) : terminal (false,two a (Z n)) := by
  apply reaches _ 1
  change terminal (turn false (two a (Z n)))
  rw [eraseTwo,show turn false (Z n)=_ from Latch.zero_turn payload false n]
  simp only [add,gapZero]
  exact zeros _ _ (by omega)

theorem clearedFour (a n : Nat) (l : 0<n) : terminal (true,four a (Z n)) := by
  apply reaches _ 1
  change terminal (turn true (four a (Z n)))
  rw [eraseFour,show turn true (Z n)=_ from Latch.zero_turn payload true n]
  simp only [add,gapZero]
  exact zeros _ _ (by omega)

theorem contract (a n c : Nat) : step.state (false,block a (4*n) c) 2=(false,block a n c) := by
  change step.turn (turn false (block a (4*n) c))=_
  rw [show 4*n=2*(2*n) by omega,evenFirst]
  exact evenSecond a n c

theorem interval (a b c : Nat) (h : 0<b) : terminal (false,block a b c) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases d : b%4=0
    · apply reaches _ 2
      rw [show b=4*(b/4) by omega,contract]
      exact ih _ (by omega) (by omega)
    by_cases r : b%2=1
    · rw [show b=2*(b/2)+1 by omega]
      exact next (oddFirst _ _ _) (clearedTwo _ _ (by omega))
    rw [show b=2*(2*(b/4)+1) by omega]
    exact next (evenFirst _ _ _) (next (oddSecond _ _ _) (clearedFour _ _ (by omega)))

theorem lengths (a : Nat) (w : Word) :
    (four a w).length=4*a+w.length ∧ (two a w).length=2*a+w.length := by
  induction a with
  | zero => simp [four,two]
  | succ a ih =>
    simp only [four,two,List.length_cons,ih.1,ih.2]
    omega

theorem fixed (a c k : Nat) :
    step.state (false,block a 0 c) (2*k)=(false,block a 0 c) ∧
    step.state (false,block a 0 c) (2*k+1)=(true,middle a 0 c) := by
  have r : step.state (false,block a 0 c) (2*k)=(false,block a 0 c) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,Machine.advance,ih]
      exact contract a 0 c
  exact ⟨r,by rw [Machine.state,r];exact evenFirst a 0 c⟩

theorem thick (a c : Nat) (h : 0<a+c) (k : Nat) :
    2≤(step.state (false,block a 0 c) k).2.length := by
  by_cases e : k%2=0
  · rw [show k=2*(k/2) by omega,(fixed a c _).1]
    simp only [block,(lengths _ _).1,gap,List.length_append,Z_length,
      List.length_cons,List.length_nil]
    omega
  rw [show k=2*(k/2)+1 by omega,(fixed a c _).2]
  simp only [middle,(lengths _ _).2,gap,List.length_append,Z_length,
    List.length_cons,List.length_nil]
  omega

end Rule30.TrackLyric.Interval
