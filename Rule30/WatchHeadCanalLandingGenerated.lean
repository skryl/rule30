import Rule30.WatchHeadCanalLandingPort

/-! Read the beginning of an actual append across an unconsumed
zero prefix on the next genuine visit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Pattern
open Compass.Pulse (Word)
variable (p : CTS.Program) (w : Word) (k r z : Nat)

theorem appended (b : r<16) (e : Unison.tapeAt p w k=true::zeros r) :
    let h := Solo.Gate.heard (port p w (k+1) 0 z r false).x
    let g := Solo.Gate.heard (port p w (k+1) 0 z r true).x
    (h ↔ (HiddenTile.Ivy.Fifo.table p k).head?=some true) ∧
    (¬h ∧ ¬g ↔ (HiddenTile.Ivy.Fifo.table p k).head?=some false) ∧
    (¬h ∧ g ↔ HiddenTile.Ivy.Fifo.table p k=[]) := by
  apply scan p w (k+1) 0 z b
  change Unison.tapeAt p w (k+1)=_
  rw [Unison.tapeAt,HiddenTile.Ivy.Fifo.tick,←Unison.tapeAt,e]
  rfl

def single (v : Word) : CTS.Program := ⟨1,by decide,fun _ => v⟩

theorem exampleTape (v : Word) :
    let h := Solo.Gate.heard (port (single v) [true,false] 1 0 z 1 false).x
    let g := Solo.Gate.heard (port (single v) [true,false] 1 0 z 1 true).x
    (h ↔ v.head?=some true) ∧ (¬h ∧ ¬g ↔ v.head?=some false) ∧ (¬h ∧ g ↔ v=[]) :=
  appended (single v) [true,false] 0 1 z (by decide) rfl

def firstTime (v : Word) := ticks (single v) (Unison.elapsed (single v) [true,false] 1)

theorem dates :
    firstTime []=2 ∧ firstTime [false]=514 ∧ firstTime [true]=770 := by decide +kernel

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
