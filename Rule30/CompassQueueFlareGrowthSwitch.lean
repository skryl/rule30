import Rule30.CompassQueueFlareGrowthWires

/-! A fixed stationary every-tick alarm for the entire language.
This finite-register decision uses neither a source clock nor
a computed stopping time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Wires
open Pulse (Word)
open CTS (next)
open Prefix (alarm)
open ForwardLoom.Switch (build applyTo)

def ops (w : Word) := build (commands w)
def code : Encoding := ForwardLoom.Switch.code ops (fun _ => .third)

theorem count (w : Word) : (ops w).length=4*w.length := by
  rw [ops,ForwardLoom.Switch.length,size]

theorem detected (w : Word) :
    Halts next target.marked (begin w) ↔ alarm.eventually (code.row w) := by
  rw [Classify.language,code,ForwardLoom.Switch.exact,ops,ForwardLoom.Switch.effect,choice]

theorem earliest (w : Word) (h : Halts next target.marked (begin w)) :
    first (code.row w) (21736*w.length+16) := by
  rw [code,ForwardLoom.Switch.encoded]
  have e := (ForwardLoom.Switch.report (commands w) .third).1
    ((choice w).mpr ((Classify.language w).mp h))
  rw [size] at e
  exact e

theorem quiet (w : Word) (h : ¬Halts next target.marked (begin w)) :
    ∀ t,¬alarm.fires (run (code.row w) t) :=
  fun _ g => h ((detected w).mpr ⟨_,g⟩)

theorem empty : ∀ t,¬alarm.fires (run (code.row []) t) :=
  quiet _ (fun ⟨i,h⟩ => Queue.silent (p:=target) (c:=begin []) rfl i h)

theorem observe (w : Word) (u v : List ForwardLoom.Switch.Command) (h : commands w=u++v) :
    let i := ForwardLoom.Toggle.atSite (ForwardLoom.Switch.front (ForwardLoom.Switch.coast (4*w.length)) (build v))
    let y := run (code.row w) (312*u.length)
    y (i+4)=decide (u.foldl applyTo .third=.first) ∧
    y (i+2)=decide (u.foldl applyTo .third=.third) := by
  rw [code,ForwardLoom.Switch.encoded,←count,ops,h,ForwardLoom.Switch.row]
  exact ForwardLoom.Switch.observe u v (ForwardLoom.Switch.packet _ .third)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Wires
