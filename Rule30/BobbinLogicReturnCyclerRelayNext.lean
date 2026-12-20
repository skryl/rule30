import Rule30.BobbinLogicReturnCyclerRelayDispatch
import Rule30.BobbinLogicReturnCyclerRelaySensor

/-! The live residue of one updated register selects and writes a
regenerating hold/increment instruction around a second, independently
loaded register. The same final readout handles both branches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

def reissue (m j : Nat) (f : Answer) : ArrayCode :=
  .more guardL m (.last fun b => ⟨0,guardR b++install j (stage f)⟩)

theorem operand (m j : Nat) (f : Answer) :
    ∃u v : Tape, ∀x,
      prepare j true (reissue x m f)=u++Reel.ticks 0 x++v := by
  exact ⟨_,_,fun _ => by rw [reissue,prepare,List.append_assoc _ _ (prepare _ _ _)]⟩

theorem destination (m j : Nat) (f : Answer) (b : Bool) :
    target b (reissue m j f)=⟨0,data b m++install j (stage f)⟩ := by
  simp only [target,reissue,pre,data,List.append_assoc]

variable {k n : Nat} {b : Bool}

theorem written (h : Hits k n b) (m j : Nat) (f : Answer) :
    let w := tape k n (reissue m j f)
    Fifo.read w (stamp w (time k))=⟨0,data b m++install j (stage f)⟩ := by
  dsimp only
  rw [binary h,destination]

theorem answer (h : Hits k n b) (m j : Nat) (f : Answer) :
    let w := tape k n (reissue m j f)
    (line source w (stamp w (time k+(6*j+10)))).reverse[2]? =
      some (f b (phase (count b j m))) := by
  dsimp only
  have e := bit b j m f
  dsimp only at e
  rw [show 6*j+10=6*j+9+1 from rfl,stamp,produced,Fifo.exact,input,Energy.install] at e
  rw [show 6*j+10=6*j+9+1 from rfl,←Nat.add_assoc _ _ 1,stamp,produced,Fifo.exact,
    turns.add,←Fifo.exact,written h]
  exact e

theorem generated :
    Hits 2 3 false ∧ Hits 2 5 true ∧ Hits 5 5 false :=
  ⟨rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
