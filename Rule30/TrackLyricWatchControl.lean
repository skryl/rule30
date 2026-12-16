import Rule30.TrackLyricLook
import Rule30.PentaTollEastStrikeGridFifoControl

/-! Two real control families. The address table is independent of
the control bit. Changing just site 7 changes a forever-silent orbit
into an infinite positive report train for every finite payload. -/
namespace Rule30.TrackLyric.WatchControl
open Penta.Toll.East.StrikeGrid.Fifo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 750000

def stock := (Reference.install false).row []
def atTick : Nat → Int := Look.site stock

theorem common (b : Bool) (u : Word) : Look.Shared ((Reference.install b).row u) stock :=
  Look.common (Reference.returnsWest b u) (fun j l => ((Reference.seed b u).base j l).trans
    ((Reference.seed false []).base j l).symm)

theorem pulse (b : Bool) (u : Word) (t : Nat) :
    run ((Reference.install b).row u) t (atTick t)=true ↔
      b=false ∧ ∃n : Nat,t=593844+524288*n := by
  rw [atTick,Look.pulse _ stock (Reference.returnsWest false []) (common b u)]
  constructor
  · rintro ⟨k,rfl,a⟩
    rw [(Reference.readings b u k).1,Reference.state] at a
    exact ⟨a.1,k-1,by omega⟩
  rintro ⟨rfl,n,rfl⟩
  refine ⟨n+1,by omega,?_⟩
  rw [show 593844+524288*n=524288*(n+1)+69556 by omega,
    (Reference.readings false u _).1,Reference.state]
  exact ⟨rfl,by omega⟩

theorem switch (u : Word) :
    let live := (Reference.install true).row u
    let halt := (Reference.install false).row u
    (∀j,halt j≠live j ↔ j=7) ∧
      (∀t,run live t (atTick t)=false) ∧
      (∀cut : Nat,∃t,cut≤t ∧ t<max cut 593844+524288 ∧ run halt t (atTick t)=true) := by
  refine ⟨Reference.difference u,fun t => ?_,fun cut => ?_⟩
  · exact Bool.eq_false_iff.mpr fun e => (by decide : true≠false) (((pulse true u t).mp e).1)
  let n := (cut-69557)/524288
  exact ⟨593844+524288*n,by unfold n;omega,by unfold n;omega,
    (pulse false u _).mpr ⟨rfl,n,rfl⟩⟩

end Rule30.TrackLyric.WatchControl
