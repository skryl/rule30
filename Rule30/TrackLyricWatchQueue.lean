import Rule30.TrackLyricWatch

/-! The one-bit address lookup reports exactly the empty phase of
the bounded FIFO. Transfer to the universal terminal cycle depends
on actual delimiter delivery to the waiting queue. -/
namespace Rule30.TrackLyric.Watch
open Penta.Toll.East.StrikeGrid.Fifo
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 900

theorem first (u : Word) {k : Nat}
    (q : queue (Drain.install.row u) k=[])
    (h : ∀j,j<k → queue (Drain.install.row u) j≠[]) :
    let x := Drain.install.row u
    let t := 524288*k+69556
    ∀v,run x v (atTick v)=true ↔ ∃n,v=t+524288*n := by
  intro x t v
  rw [pulse]
  constructor
  · rintro ⟨j,rfl,z⟩
    have b : k≤j := Nat.le_of_not_lt fun l => h _ l z
    exact ⟨j-k,by unfold t;omega⟩
  rintro ⟨n,rfl⟩
  exact ⟨k+n,by unfold t;omega,Drain.persists q _ (by omega)⟩

theorem wait (u : Word) {k : Nat} (q : queue (Drain.install.row u) k=[])
    {cut : Nat} (a : 524288*k≤cut) :
    ∃t,cut≤t ∧ t<cut+524288 ∧ run (Drain.install.row u) t (atTick t)=true := by
  let j := (cut+454731)/524288
  refine ⟨524288*j+69556,by unfold j;omega,by unfold j;omega,(pulse _ _).mpr
    ⟨j,rfl,Drain.persists q j (by unfold j;omega)⟩⟩

theorem late (u : Word) (cut : Nat) :
    (∃t,cut≤t ∧ run (Drain.install.row u) t (atTick t)=true) ↔
      ∃k,queue (Drain.install.row u) k=[] := by
  constructor
  · rintro ⟨t,_,z⟩
    obtain ⟨k,_,q⟩ := (pulse u t).mp z
    exact ⟨k,q⟩
  rintro ⟨k,q⟩
  obtain ⟨t,l,_,z⟩ := wait u q (cut:=cut+524288*k) (by omega)
  exact ⟨t,by omega,z⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Bridge.Delivery Track.Latch.Fixed.program (Sender.input p s)
      ((Bridge.install aux).row (Sender.input p s))) (cut : Nat) :
    let x := (Bridge.install aux).row (Sender.input p s)
    (∃t,cut≤t ∧ run x t (atTick t)=true) ↔ Two.CM.Terminates p s := by
  have e := Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have r := (Two.CM.correct p s).trans (Two.CM.partialRun p s)
  rw [Bridge.install,Release.mountRow] at h ⊢
  exact (late _ cut).trans ((Bridge.empty e h).trans r)

end Rule30.TrackLyric.Watch
