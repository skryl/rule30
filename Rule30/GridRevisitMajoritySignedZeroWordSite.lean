import Rule30.GridRevisitMajorityHigherShiftWordSite
import Rule30.GridRevisitMajoritySignedZeroWord
import Rule30.GridRevisitMajoritySignedZeroImage

/-!
The first differing operand digit after a fixed signed launch
has a known address at tick zero. The statement allows completely
unrelated later digits. It does not rely on a blank prefix.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Word
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail Profile TwentyThree.ArrayBit.Parallel Field.Pair.Trio
open Higher.Shift.Word
open LampStop.Borrow.Script (Job)
set_option maxHeartbeats 1100000
set_option Elab.async false

variable {p : List Op} {a : Input} {u w z : List Bool} {v : List Job} {r : Nat}

private theorem fixed (p : List Op) (a : Input) (s c : Tape) (j i : Int)
    (l : j-↑(time p)<i) : Layout.board p a s j i=Layout.board p a c j i := by
  have e := Script.size p.length
  unfold time at l
  rw [Layout.board,Layout.board,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row]
  split
  · rfl
  have q : ∀k<Script.port p.length,Layout.raw p a s k=Layout.raw p a c k :=
    (Mode.fixed p a Logic.boot).same _ _
  exact Field.Machine.Fixed.tickSame q 8 _ (by omega)

theorem panel (d : Safe p a 0) (r : Nat) (w : List Bool) (v : List Job) :
    Panel (board p r w v a) (time p) (origin (time p) r w v) (positive p a) := by
  have h := issued d r w v
  rw [show center p r w v-1=origin (time p) r w v-2 by unfold center;omega] at h
  refine ⟨h.lead,?_⟩
  rw [show origin (time p) r w v-1=origin (time p) r w v-2+1 by omega]
  exact h.side

theorem location (d : Safe p a 0) (e : w.length=z.length) (u : List Bool) (r : Nat) (v : List Job) :
    Rightmost (board p r (u++false::w) v a) (board p r (u++true::z) v a)
      (address (time p) r (u++false::w) v u.length) := by
  apply Installed.location (installed d _ _ _) (installed d _ _ _) e (panel d _ _ _) (panel d _ _ _)
  intro i l
  have q := Higher.Shift.Word.aligned (w:=u++false::w) (z:=u++true::z) (time p) r v
    (by simp [e])
  rw [board,board,center,center,←q]
  exact fixed _ _ _ _ _ _ l

end Rule30.Grid.Revisit.Majority.Signed.Zero.Word
