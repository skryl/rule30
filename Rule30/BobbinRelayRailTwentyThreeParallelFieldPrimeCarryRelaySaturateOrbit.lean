import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateBoard

/-!
Inspect any generated bit and use it immediately on the unmodified orbit. Each count table can drive the next independently programmed block or the unbounded periodic stock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

namespace Reader

variable (h : Reader α) (r : α → Bool)

theorem boot (v : Series α) (w : Cascade.Block α) :
    Cascade.AtPoint (steps (h.initial r v w) h.point.tick) h.point (h.choice r)
      (path r h.point v (Cascade.lastTape r w)) := by
  rw [initial,Cascade.finalLatch,grouped]
  exact h.start _ _

theorem visit (u v : Series α) (w : Cascade.Block α) (e : safe r (h.choice r) u) :
    let p := finish h.point u
    Cascade.AtPoint (steps (h.initial r (u++v) w) p.tick) p (result r (h.choice r) u)
      (path r p v (Cascade.lastTape r w)) := by
  have q := h.boot r (u++v) w
  rw [path_append] at q
  exact follow h.valid q e

theorem read (u v : Series α) (w : Cascade.Block α) (e : safe r (h.choice r) u) :
    let p := finish h.point u
    Rule30.run (h.board r (u++v) w) (p.tick+9) (p.site-1)=result r (h.choice r) u :=
  Cascade.Seen.read ⟨_,natural _ _,h.visit r u v w e⟩

theorem endAt (u : Series α) (w : Cascade.Block α) (e : safe r (h.choice r) u) :
    Cascade.Seen (Rule30.run (h.board r u w)) (finish h.point u) (result r (h.choice r) u)
      (Cascade.lastTape r w) :=
  ⟨_,natural _ _,follow h.valid (h.boot r u w) e⟩

/-- After all tests, run any programmed signed block on the same orbit. -/
theorem observe (u : Series α) (w : Cascade.Block α) (e : safe r (h.choice r) u) (k : Nat)
    (g : Motion.Legal (Motion.Input.code w) (Motion.Input.data r w) ⟨0,result r (h.choice r) u⟩ k) :
    let p := finish h.point u
    let t := p.tick+4008*k
    let y := p.site-1842*↑k
    let a := Motion.state (Motion.Input.code w) (Motion.Input.data r w) ⟨0,result r (h.choice r) u⟩ k
    Rule30.run (h.board r u w) (t+2499) (y-1049)=decide (a.count=0) ∧
      Rule30.run (h.board r u w) (t+12*a.count+9) (y+12*↑a.count-1)=a.bit :=
  (h.endAt _ _ _ e).observe (last h.valid u) k g

/-- Empty periodic stock counts upwards on a low result and stays zero on high. -/
theorem report (u : Series α) (e : safe r (h.choice r) u) (k : Nat) :
    let p := finish h.point u
    Rule30.run (h.board r u []) (p.tick+4008*(k+1)+2499)
      (p.site-1842*↑(k+1:Nat)-1049)=result r (h.choice r) u :=
  (h.endAt _ _ _ e).report (last h.valid u) k

end Reader

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
