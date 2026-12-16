import Rule30.CouplerReedFuse
import Rule30.CopperFuseEncode

/-! The physical tap, transported second operand, computed wire,
carried wire and stationary observation agree on one Fuse encoder. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Duo (active negative)
open Fuse (start plate)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable (n : Nat) (a b : Bool)

theorem fuseResult :
    let x := Fuse.encoding.row (Fuse.input n a b)
    let c := Fuse.sender n a b
    let s := CTS.initial Flag.program (Fuse.input n a b)
    let T := span (Fuse.setup n)
    run x T 31=a ∧ run x T 29=(!b) ∧
    run x (T+2) 29=(!(a && b)) ∧ run x (T+43) 8=run x (T+2) 29 ∧
    (∃v, Queue.Binary.parse c 18 (c.row (Fuse.epoch n b)) (Fuse.count n) (a::b::v)=true) ∧
    ((∃t, report x t) ↔ Flag.Contains c (c.row (Fuse.epoch n b))) ∧
    ((∃t, report x t) ↔ Halts CTS.next Flag.detected s) ∧
    ((∃t, report x t) ↔ Halts CTS.next CTS.halted s) ∧
    ((∃t, word x t) ↔ Halts CTS.next CTS.halted s) := by
  obtain ⟨y,z⟩ := fuseEvent (Fuse.setup n) a b (Fuse.thick n)
  obtain ⟨e,h⟩ := Fuse.outcome n a b
  obtain ⟨f,g⟩ := Fuse.received (Fuse.setup n) a b (Fuse.thick n)
  obtain ⟨_,_,p,r⟩ := Fuse.joint n a b
  dsimp only
  rw [Fuse.installed]
  exact ⟨f,g,Fuse.wire _ _ _ (Fuse.thick n),(fuseWire _ _ _ (Fuse.thick n)).1,p,
    y.trans r.symm,y.trans h.symm,y.trans e.symm,z.trans e.symm⟩

theorem fuseSignal (h : active a b) :
    let x := Fuse.encoding.row (Fuse.input n a b)
    let t := span (Fuse.setup n)+978
    Onset (report x) t ∧ Onset (word x) t := by
  rw [Fuse.installed]
  exact fuseFirst _ _ _ (Fuse.thick n) h

theorem fuseSilence (t : Nat) :
    let x := Fuse.encoding.row (Fuse.input n true true)
    ¬report x t ∧ ¬word x t := by
  rw [Fuse.installed]
  exact fuseNever _ (Fuse.thick n) t

end Rule30.Coupler.Reed
