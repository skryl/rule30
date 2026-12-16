import Rule30.QueueVetoRidgeTest

/-! One finite-state race independent of payload width, and a growing
interpreted queue on precisely the same rows. For every nonhalting
case the race rejects before any payload symbol can reach the detector.
The compact reader still uses external coordinates and times. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

variable (a b : Bool) (w : Word)

theorem layout :
    (∀x<14-((install a b w).width:Int),row a b w x=bit (x-12)) ∧
    (∀x≥(39:Int),row a b w x=false) := by
  refine ⟨(install a b w).lower,?_⟩
  intro x h
  exact ((install a b w).upper _ (by omega)).trans (Race.blank _ _ _ h)

theorem shielded {x : Int} (l : -844≤x) (e : x≠35) (f : x≠34)
    (c d : Bool) (z : Word) : row a b w x=row c d z x := by
  rw [row,row,Board.upper _ _ l,Board.upper _ _ l,Race.fixed a b c d x e f]

theorem distinctPositions {p q : Nat} (h : p<q) :
    axis a b w q<axis a b w p := by
  have s := (install a b w).decrease (slot a b p)
  have g := (install a b w).nonincreasing
    (j:=slot a b p+1) (k:=slot a b q) (by unfold slot;omega)
  unfold axis
  omega

theorem integrated :
    (Race.alarm (row a b w) ↔ Halts CTS.next CTS.halted (initial a b w)) ∧
    (∀k,tape a b w k≠[] →
      run (row a b w) (stamp a b w k).date
        ((install a b w).rank k+↑(stamp a b w k).date)=(tape a b w k).head?.getD false) ∧
    (¬Race.alarm (row a b w) → ∀n,n+7≤7*(tape a b w (n+3)).length) := by
  refine ⟨exactAlarm a b w,heads a b w,?_⟩
  intro g
  have h : answer a b=false := by
    cases p : answer a b
    · rfl
    exact False.elim (g ((exactAlarm a b w).mpr ((halts a b w).mpr p)))
  exact liveGrowth a b w h

theorem payload {j : Nat} {v : Bool} (h : w[j]?=some v) (l : answer a b=false) :
    (install a b w).raw (axis a b w (2*j+1))=v ∧
    value a b w (2*j+1) (writeTime a b w)=v ∧
    writeTime a b w+2^(902+extra a b+4*w.length)≤readTime a b w (2*j+1) ∧
    value a b w (2*j+1) (readTime a b w (2*j+1))=v ∧
    diagnostic a b w (2*j+1) (readTime a b w (2*j+1))
      (site a b w (2*j+1) (readTime a b w (2*j+1)))=(!v) := by
  have e := stored a b w (rawSymbol w h) l
  exact ⟨e.1,e.2.2.1,margin a b w l (2*j+1),e.2.2.2.2,reversal a b w h l⟩

end Rule30.QueueVeto.Ridge
