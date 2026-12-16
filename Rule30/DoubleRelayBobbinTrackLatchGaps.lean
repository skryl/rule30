import Rule30.DoubleRelayBobbinTrackLatchRestart

/-! On the terminal cycle every high, including the fourth one,
occurs at a phase whose appendant passes the residue test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Clock
open HiddenTile.Ivy.Fifo (Word line config cursor)
open Rotor.Front.Pair.Compass
open TrackClock (accepts gap strobes)
set_option Elab.async false

variable {P v : Word} {H : Prop} {launch : Bool} {j : Nat}

theorem accepted (P v : Word) (launch : Bool) (j : Nat) :
    accepts (gap (trace P v launch) j) ↔
    accepts (gap (strobes (table P) (Weave.input v)) j) := by
  cases launch
  · rfl
  rw [trace,if_pos rfl]
  simp only [accepts,TrackClock.sameGap]

theorem high (h : Emitter P v H) (e : accepts (gap (trace P v launch) j)) :
    High (initial P v) j :=
  TrackClock.realHigh (p:=table P) (w:=Weave.input v)
    (h.ongoing j) ((accepted P v launch j).mp e)

theorem phase (h : Emitter P v H) (j : Nat) :
    (iterateSource CTS.next (initial P v) j).phase.val=j%8 := by
  have d := HiddenTile.Ivy.Fifo.phase (p:=table P) (w:=Weave.input v)
    (k:=j) (h.ongoing j)
  exact congrArg Fin.val d

theorem permitted (h : Emitter P v H) (launch : Bool) (j : Nat)
    (e : High (initial P v) j) (a : j%8=0 ∨ j%8=2 ∨ j%8=4) :
    accepts (gap (trace P v launch) j) := by
  apply (accepted _ _ _ _).mpr
  refine TrackClock.qualifies ⟨e,?_⟩
  change accepts (1+Queue.body ((table P).rules (iterateSource CTS.next (initial P v) j).phase))
  rw [show (iterateSource CTS.next (initial P v) j).phase=cursor (table P) j from
    Fin.ext (phase h j)]
  rcases a with t|t|t
  · rw [show cursor (table P) j=(0 : Fin 8) from Fin.ext t]
    change accepts (1+Queue.body [false,false,true,false,false,false,false,false,false,false,false,false])
    unfold accepts
    decide
  · rw [show cursor (table P) j=(2 : Fin 8) from Fin.ext t]
    change accepts (1+Queue.body [true,false,false,false,false,false,false,false])
    unfold accepts
    decide
  rw [show cursor (table P) j=(4 : Fin 8) from Fin.ext t]
  change accepts (1+Queue.body [false,false,false,false,false,false,true,false,false,false,false,false])
  unfold accepts
  decide

theorem locked_high (h : Emitter P v H) (x : H) :
    ∃j,∀launch i,accepts (gap (trace P v launch) (j+i)) ↔
      i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  obtain ⟨j,a⟩ := h.stable x
  have s : iterateSource CTS.next (initial P v) j=seed P := (a 0).1
  have e : j%8=0 := by rw [←phase h j,s];rfl
  refine ⟨j,fun launch i => ?_⟩
  have y : High (initial P v) (j+i) ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
    rw [High,Code.plus,s,←high_iff P];rfl
  exact ⟨fun d => y.mp (high h d),fun d => permitted h launch _ (y.mpr d) (by omega)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Clock
