import Rule30.TrackFlagClusterListen

/-! Both universal zero-tail interpreters support the retimed
one-cell path. The same path works for every source program
and input after fixing the interpreter and m. -/
namespace Rule30.TrackPairRead.Cluster
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Slate.Shift (strobe)
open TrackFlag.Glide (firstRule)
open DoubleRelay.Bobbin.Track
open Solo (Stamp stamp)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem safe {p : CTS.Program} (a : Stamp p) (w : Word) (m r t : Nat) :
    let f := input (strobe p) m ((Queue.code p).row w)
    listen p m (fromTick f r) r t=true → Halts CTS.next CTS.halted (CTS.initial p w) := by
  dsimp only
  rw [agrees]
  split
  · intro h
    obtain ⟨j,_,u⟩ := (atTick a w m t).mp h
    obtain ⟨_,_,d⟩ := (Solo.atTick a w j).mp u
    exact TrackFlag.Slate.noFalse d
  exact fun h => False.elim (Bool.false_ne_true h)

theorem tail {p : CTS.Program} (a : Stamp p) (w : Word) (m r cut : Nat) :
    let f := input (strobe p) m ((Queue.code p).row w)
    (∃t,cut<t ∧ listen p m (fromTick f r) r t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,h⟩
    exact safe a w m r t h
  intro h
  obtain ⟨j,l,d⟩ := (Solo.tail a w (cut+horizon m r)).mpr h
  have u : j≤liftTime p m j := Nat.le_add_left ..
  refine ⟨liftTime p m j,by omega,?_⟩
  rw [agrees,if_pos (by omega)]
  exact (atTick a w _ _).mpr ⟨j,rfl,d⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (m r cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    let f := input (strobe Fixed.source) m x
    (∃t,cut<t ∧ listen Fixed.source m (fromTick f r) r t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Fixed.P)) _ m r cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (m r cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    let f := input (strobe Twin.Fixed.program) m x
    (∃t,cut<t ∧ listen Twin.Fixed.program m (fromTick f r) r t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Twin.Fixed.P)) _ m r cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Cluster
