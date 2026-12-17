import Rule30.PentaTollEastStrikeGridFifoCadenceQuarter
import Rule30.DoubleRelayBobbinTrackLatchBellGap

/-! At a genuine phase-zero high, the first eight tape symbols are
forced whenever at least eight symbols remain. This pins every low
digit required by the quarter-period test. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (rest)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 850

variable {P w : Word} {H : Prop} {i k : Nat} (h : Latch.Emitter P w H)

include h in
theorem quiet (a : High (Latch.initial P w) k) (p : k%8=0) (l : k<i) (u : i<k+8) :
    ¬High (Latch.initial P w) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro b
    have v := Latch.Bell.legal h (i:=k) (j:=i)
      ⟨a,b,l,fun j q z => ih j z q (by omega)⟩
    rw [p,Latch.Bell.valid] at v
    omega

include h in
theorem pinned (a : High (Latch.initial P w) k) (p : k%8=0)
    (d : 8≤(rest P w k).length) : marker <+: rest P w k := by
  have e (j : Nat) (l : j<8) : (rest P w k)[j]?=some (decide (j=0)) := by
    have g : j<(iterateSource CTS.next (Latch.initial P w) k).tape.length :=
      (show j<(rest P w k).length from by omega)
    change (iterateSource CTS.next (Latch.initial P w) k).tape[j]?=_
    rw [←(Timing.cut _ _ g).2,←Code.plus]
    by_cases z : j=0
    · rw [z,Nat.add_zero];exact a
    rw [decide_eq_false z]
    have t := quiet h a p (i:=k+j) (by omega) (by omega)
    rw [High,Code.plus,(Timing.cut _ _ g).2,List.getElem?_eq_getElem g] at t
    rw [Code.plus,(Timing.cut _ _ g).2,List.getElem?_eq_getElem g]
    exact congrArg some (Bool.eq_false_iff.mpr (fun b => t (congrArg some b)))
  have f : (rest P w k).take 8=marker := by
    apply List.ext_getElem
    · rw [List.length_take,Nat.min_eq_left d];rfl
    intro j l u
    change j<8 at u
    rw [List.getElem_take]
    have g := e j u
    rw [List.getElem?_eq_getElem (by omega)] at g
    rw [Option.some.inj g]
    exact (show ∀i : Fin 8,decide (i.val=0)=marker[i.val] from by decide) ⟨j,u⟩
  refine ⟨(rest P w k).drop 8,?_⟩
  rw [←f,List.take_append_drop]

include h in
theorem phase {j : Nat} (s : iterateSource CTS.next (Latch.initial P w) j=Latch.seed P) :
    j%8=0 ∧ rest P w j=marker := by
  rw [←Latch.Clock.phase h j,s]
  change _ ∧ (iterateSource CTS.next (Latch.initial P w) j).tape=marker
  rw [s]
  exact ⟨rfl,rfl⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
