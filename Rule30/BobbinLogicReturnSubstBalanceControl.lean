import Rule30.BobbinLogicReturnSubstBalanceSlot
import Rule30.BobbinLogicReturnChannelPaths

/-!
A fixed terminal steers the two mode cursors to the two decoders.
The terminal leaves a suffix that can depend on the mode, never on
the word or its width. No terminal erasure is assumed.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
open Drift (Sends)
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def next (b : Bool) := (lane b).tail ++ [0]
def Works (z : Tape) := ∀b,act z (lane b)=next b
def rest (z : Tape) (b : Bool) := below z (lane b)

theorem possible : ∃z,Works z := by
  let f (i : Digit) : Bool := i=1
  let u (i : Digit) := (lane (f i)).tail
  let v (i : Digit) := (next (f i)).tail
  have a : ∀i,(u i).length=15 := by decide +kernel
  have d : ∀i,(v i).length=15 := by decide +kernel
  obtain ⟨z,h⟩ := Channel.Paths.all 15 4 u v a d
  refine ⟨z,fun b => ?_⟩
  cases b
  · exact h 0
  exact h 1

variable {z : Tape}

theorem finish (h : Works z) (w : Word) (b : Bool) :
    turns ⟨select b,binary (layer w)++z⟩ 16=⟨0,binary (update b w)++rest z b⟩ := by
  have e : select b :: act z (lane b)=lane b++[0] := by
    rw [h b]
    cases b <;> rfl
  have a := bare b w
  rw [show 16=(lane b).length by cases b <;> rfl,Fifo.Scale.joined a.1 e,a.2]
  rfl

theorem controlled (h : Works z) (w : Word) (b : Bool) :
    turns (scan 0 (input z w b)) 38=⟨0,binary (update b w)++rest z b⟩ := by
  rw [installed,show 38=22+16 by rfl,turns.add,checkpoint,finish h]

theorem switched (h : Works z) (w : Word) (b : Bool) :
    let t := input z w b
    read t (stamp t 38)=⟨0,binary (update b w)++rest z b⟩ ∧
    line source t (stamp t 39)=children (binary (update b w)++rest z b) := by
  dsimp only
  constructor
  · rw [Fifo.exact,controlled h]
  rw [stamp,produced,Fifo.exact,controlled h]

theorem switch :
    ∃z,∀w b,
      let t := left z w ++ b::right
      read t (stamp t 22)=⟨select b,binary (layer w)++z⟩ ∧
      read t (stamp t 38)=⟨0,binary (update b w)++rest z b⟩ := by
  obtain ⟨z,h⟩ := possible
  exact ⟨z,fun w b => ⟨balanced z w b,(switched h w b).1⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
