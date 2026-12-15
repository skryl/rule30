import Rule30.CompassBellCrestTempoFieldCarryChimeSwitch

/-! The two raw edits are tested at their actual dates. Up to the
eastbound return, the reporting column has exactly three differences
under either single edit, including every tick before the guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)
open Fir (view)

theorem far (x : Row) (j : Int) (e : Bool) (n : Nat)
    (h : Oak.station+↑n<j) : run (Duo.mark x j e) n Oak.station=run x n Oak.station := by
  cases e
  · rfl
  apply light_cone
  intro i _ l
  rw [Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (by omega)]

theorem before (x : Row) (k t : Nat) (e f : Bool) (h : t<1668) :
    Recur.trace x k e f (period*k+t) Oak.station=run x (period*k+t) Oak.station := by
  let p := period*k+1100
  let a := Recur.gate x k 0
  have d := Carry.date a
  rw [Recur.trace]
  split
  · rfl
  rename_i l
  have u : run (Carry.first (run x p) (-1182) e) (period*k+t-p) Oak.station=
      run x (period*k+t) Oak.station := by
    rw [Carry.first,far _ _ _ _ (by unfold Oak.station p;omega),←run_add,
      show p+(period*k+t-p)=period*k+t by unfold p;omega]
  split
  · exact u
  rename_i m
  rw [Carry.next,far _ _ _ _ (by unfold Oak.station;omega),←run_add,
    show delay (Recur.gate x k 0)+(period*k+t-(period*k+1100+delay (Recur.gate x k 0)))=
      period*k+t-p by unfold p;omega]
  exact u

theorem middle (w : Word) (k t : Nat) (e f : Bool) (h : 1668≤t) (u : t<9184) :
    Recur.trace (seed w) k e f (period*k+t) Oak.station=sensor w false (period*k+t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have g := Recur.start ((loaded w).1.live k).1.covered
  have a := g.output (Recur.lock _) e f
  have b := g.advance (Recur.lock _)
  change _=run (seed w) (period*k+(1668+n)) Oak.station
  rw [←Nat.add_assoc,Recur.past,run_add (seed w) (period*k+1668),run_add (seed w) (period*k)]
  exact light_cone (fun i _ hi =>
    (a.2 i (by unfold Oak.station at hi;omega)).trans (b.2 _ (by unfold Oak.station at hi;omega)).symm)

theorem across (w : Word) (k t : Nat) (e f : Bool) (l : 9184≤t) (h : t<period) :
    Recur.trace (seed w) k e f (period*k+t) Oak.station≠sensor w false (period*k+t) ↔
      Recur.gap t ∧ e≠f := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have g := (loaded w).1
  have r := g.live k
  have a := g.bridge k e f
  have b := r.1.transmit
  rw [r.2] at b
  have d := a.common b (t:=u) (by unfold period at h;omega)
  rw [Recur.release,Recur.out,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add] at d
  have eq (z : Bool) : Recur.flip z e f≠z ↔ e≠f := by
    cases z <;> cases e <;> cases f <;> decide
  rw [show Ash.pulse u ↔ Recur.gap (9184+u) by unfold Ash.pulse Recur.gap;omega,
    show Recur.result (Recur.state (menu w) (seed w 0) k) (menu w k)=
      emits (menu w) (seed w 0) k by rfl,eq] at d
  change Recur.trace (seed w) k e f _ Oak.station≠run (seed w) _ Oak.station ↔ _
  rw [show period*k+(9184+u)=period*k+1668+(7516+u) by omega,Recur.past,
    show period*k+1668+(7516+u)=period*k+(9184+u) by omega,run_add (seed w) (period*k)]
  exact d

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
