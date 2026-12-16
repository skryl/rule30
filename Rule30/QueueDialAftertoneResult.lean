import Rule30.QueueDialAftertoneTrain

/-! Even the full future strictly east of a ray cannot authenticate the angular train from any fixed set of clock residues. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "beginAt" => Quadrant.instant
local notation "dateAt" => Quadrant.beat
local notation "pointAt" => Quadrant.point
local notation "slots" => Quadrant.count


def deck (p : CTS.Program) (w : Word) (n M h s : Nat) (m : Fin (slots n)) :=
  view M h (bed p w) (Bearing.ray p w n) (dateAt p w n m.val+s)

theorem collision (p : CTS.Program) (w : Word) (n M h s : Nat)
    (e : Alias p w n M h s) : deck p w n M h s=deck p w n M h 0 := by
  funext m
  rw [deck,deck,Nat.add_zero]
  exact e.same _ m.isLt

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

theorem replica (M h j : Nat) (g : 0<M) (y : M≤j) (l : h≤j) :
    ∃s',Alias source (input p s) (tick j) M h s' := by
  have t := Penta.Pulse.tick_bound j
  exact beyond _ _ _ _ _ (live p s (tick j)) g (by omega) (by omega)

theorem spoof (never : ¬Two.CM.Terminates p s) (M h j : Nat)
    (g : 0<M) (y : M≤j) (l : h≤j)
    (permit : (Fin (slots (tick j)) → View) → Prop)
    (ok : permit (deck source (input p s) (tick j) M h 0)) :
    let w := input p s
    let n := tick j
    ∃u,Alias source w n M h u ∧ permit (deck source w n M h u) ∧
      ∀m<slots n,Quadrant.read source w n m=false ∧
        run (bed source w) (dateAt source w n m+u) (pointAt source w n m+↑u)=true := by
  intro w n
  obtain ⟨u,z⟩ := replica p s M h j g y l
  have t : (flow source w n).head?≠some true :=
    fun f => never ((Penta.Pulse.terminates p s).mp ⟨j,f⟩)
  exact ⟨u,z,by rw [collision _ _ _ _ _ _ z];exact ok,
    fun m f => ⟨Bool.eq_false_iff.mpr (mt (Quadrant.reads _ _ _ (live p s n) m).mp t),
      (z.opposite m f).mpr t⟩⟩

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
