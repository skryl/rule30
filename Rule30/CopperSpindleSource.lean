import Rule30.CopperSpindleSelection

/-! A width-only sample of the first generated tape is the parity bit. It selects a substitution which returns to an immortal five-cell orbit or dies out. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
set_option Elab.async false

def stops (w : Word) := Weave.Stops (machine P).compile (input w)

theorem middle (w : Word) :
    ((machine P).state (input w) 1).2[8*(6*scale w.length)+4]?=some (active w) := by
  rw [show (machine P).state (input w) 1=(false,sub (deck w)) from load _]
  have g := bound w.length
  have q := balance w
  dsimp only
  rw [selects _ _ (by omega),strip,List.getElem?_append_left
    (by rw [List.length_append,size,List.length_replicate,slot];omega),
    List.getElem?_append_right (by rw [size,slot];omega),size,List.getElem?_replicate,if_pos
      (by unfold slot;omega)]

theorem tail (w : Word) (g : active w=true) :
    sub (strip w)=z (slot w)++copies (8*scale w.length) P++z (40*scale w.length-slot w) := by
  rw [strip,g,add,add,empty,empty,ones]

theorem factor (n : Nat) : 2^(n.log2+6)=16*scale n := by
  rw [scale,show n.log2+6=n.log2+2+4 by omega,Nat.pow_add,Nat.mul_comm]

theorem returns (w : Word) (g : active w=true) :
    (machine P).state (input w) (4+(w.length.log2+6+2))=(false,P) := by
  rw [Weave.Machine.advance,scans]
  have d := interval w
  have m := bound w.length
  have b := balance w
  have r : P.length=5 := rfl
  apply TrackSignal.choose P _ _ true
  · rw [tail w g,List.length_append,List.length_append,size,size,width,r,factor];omega
  rw [tail w g,factor,List.getElem?_append_left (by rw [List.length_append,size,width,r];omega),
    List.getElem?_append_right (by rw [size,slot];omega),size,repeated _ _ _ (by rw [r];omega),
    r,show (16*scale w.length*2-slot w)%5=2 by unfold slot;omega]
  rfl

theorem blanks (i j : Nat) : z i++z j=z (i+j) := by
  induction i with
  | zero => simp [z]
  | succ i ih =>
    unfold z at ih ⊢
    rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem vacant (w : Word) (g : active w=false) :
    (machine P).state (input w) 4=(false,z (48*scale w.length)) := by
  rw [scans,strip,g,add,add,empty,empty,show sub (List.replicate (8*scale w.length) false)=z (8*scale w.length) from empty _,
    blanks,blanks]
  have := interval w
  rw [show slot w+8*scale w.length+(40*scale w.length-slot w)=48*scale w.length by omega]

theorem verdict (w : Word) : stops w ↔ active w=false := by
  rw [stops]
  cases g : active w
  · rw [Track.shifted _ _ 4,vacant w g]
    exact iff_of_true (Track.zero _ _) rfl
  rw [Track.shifted _ _ (4+(w.length.log2+6+2)),returns w g]
  exact iff_of_false (TrackSignal.immortal anchor) (by decide)

end Rule30.Copper.Spindle
