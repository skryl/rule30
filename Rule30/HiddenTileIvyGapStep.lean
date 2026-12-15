import Rule30.HiddenTileIvyGap

/-! The full source word and target predicate are recovered
from the phase and packet. A leading zero always leaves its
suffix intact. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Fifo (line takeOne)
open Twig (state)
open Willow (Slot older)

variable {n k : Nat} {c b : Bool} {i : Slot}

theorem zero (n k : Nat) (c : Bool) : control n c k 0=0 := by
  simp [control]

theorem empty (n k : Nat) : tape n k 0=[] := by simp [tape]

theorem payload.tail (a : Fifo.Word) (m : Nat) :
    takeOne a (payload (m+1))=payload m := rfl

theorem lower (a : 0<phase n k) (l : phase n k<last n) :
    takeOne (Fifo.table (program n c) k) (tape n k 1)=payload (last n-(phase n k+1)) := by
  rw [tape,if_neg (by decide),if_pos rfl,if_neg (by omega),
    show last n-phase n k=last n-(phase n k+1)+1 by omega,payload.tail]

theorem good.step (a : good n k i) (c : Bool) :
    good n (k+1) (control n c k i) ∧
    tape n (k+1) (control n c k i)=takeOne (Fifo.table (program n c) k) (tape n k i) := by
  have g : 1<zeros n := by unfold zeros;omega
  have u : 1<last n := by unfold last;omega
  rcases a with rfl|⟨z,rfl|rfl⟩|⟨a,l,rfl⟩|⟨z,rfl⟩
  · rw [zero,empty,empty]
    exact ⟨Or.inl rfl,rfl⟩
  · rw [control,if_pos z,if_neg (by decide),empty,tape,if_neg (by decide),if_pos rfl,if_pos z]
    exact ⟨Or.inl rfl,rfl⟩
  · have e := forward (show phase n k<last n by omega)
    rw [control,if_pos z,if_pos rfl,table,z]
    refine ⟨Or.inr (Or.inr (Or.inl ⟨by omega,by omega,rfl⟩)),?_⟩
    rw [tape,if_neg (by decide),if_pos rfl,if_neg (by omega),
      show last n-phase n (k+1)=zeros n by unfold last;omega]
    rfl
  · have e := forward l
    rw [lower a l,control,if_neg (by omega),if_neg (by omega),if_pos rfl]
    by_cases w : phase n k=zeros n
    · rw [if_pos w]
      have r : phase n (k+1)=last n := by unfold last;omega
      refine ⟨Or.inr (Or.inr (Or.inr ⟨r,rfl⟩)),?_⟩
      rw [show last n-(phase n k+1)=0 by omega]
      rfl
    rw [if_neg w]
    have r : phase n (k+1)<last n := by unfold last at *;omega
    refine ⟨Or.inr (Or.inr (Or.inl ⟨by omega,r,rfl⟩)),?_⟩
    rw [tape,if_neg (by decide),if_pos rfl,if_neg (by omega),e]
  have e := wrap z
  rw [control,if_neg (by omega),if_pos z,table,z,
    if_neg (show ¬last n%2=0 by unfold last zeros;omega)]
  cases c with
  | false => exact ⟨Or.inl rfl,rfl⟩
  | true => exact ⟨Or.inr (Or.inl ⟨e,Or.inr rfl⟩),rfl⟩

theorem good.head (a : good n k i) :
    (tape n k i).head?.getD false=older i := by
  rcases a with rfl|⟨z,rfl|rfl⟩|⟨a,l,rfl⟩|⟨z,rfl⟩
  · rfl
  · rw [tape,if_neg (by decide),if_pos rfl,if_pos z];rfl
  · rfl
  · rw [tape,if_neg (by decide),if_pos rfl,if_neg (by omega),
      show last n-phase n k=last n-(phase n k+1)+1 by omega]
    rfl
  rfl

theorem good.empty (_a : good n k i) : tape n k i=[] ↔ i=0 := by
  unfold tape
  split
  · exact iff_of_true rfl (by assumption)
  split
  · split
    · exact iff_of_false (by decide) (by assumption)
    simp [payload, *]
  exact iff_of_false (by decide) (by assumption)

theorem source (n : Nat) (c b : Bool) (k : Nat) :
    let i := state (control n c) 0 (header b) k
    good n k i ∧ tape n k i=line (program n c) [b] k := by
  induction k with
  | zero =>
    have e := start n
    cases b with
    | false =>
      refine ⟨Or.inr (Or.inl ⟨e,Or.inl rfl⟩),?_⟩
      change tape n 0 1=[false]
      rw [tape,if_neg (by decide),if_pos rfl,if_pos e]
    | true => exact ⟨Or.inr (Or.inl ⟨e,Or.inr rfl⟩),rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [state,Nat.zero_add,Fifo.tick,←ih.2]
    exact ih.1.step c

end Rule30.HiddenTile.Ivy.Gap
