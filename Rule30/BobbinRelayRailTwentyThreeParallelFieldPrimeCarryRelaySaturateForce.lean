import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateOrbit

/-!
The independent intervention diagnostic changes one generated cell and checks the full ensuing sequence. The natural computation performs no intervention.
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

variable {p : Cascade.Point} {r : α → Bool} {w : Instruction α}

theorem swap (e : p.valid)
    (h : Cascade.AtPoint (steps x p.tick) p b (w.tapeAt p r s)) (q : w.valid r d) :
    Cascade.Seen (changed (Rule30.run (RingScan.row x)) (p.tick+9) (p.site-1) d)
      (w.advance p) (w.output r d) s := by
  have k := (edit x (p.tick+9) p.wall d).next (159+w.lag p)
  rw [show (↑(p.tick+9:Nat):Int)-↑(p.wall+10:Nat)=p.site-1 by unfold Cascade.Point.site;omega,
      steps_add x p.tick 9,show p.tick+9+(159+w.lag p)=(w.advance p).tick by
        have t := Instruction.time e w;omega] at k
  exact ⟨_,k,Instruction.force e.1 h q⟩

namespace Reader

theorem force (h : Reader α) (r : α → Bool) (u v : Series α) (w : Cascade.Block α) (a : Instruction α)
    (d : Bool) (e : safe r (h.choice r) u) (q : safe r d (a::v)) :
    let p := finish h.point u
    let y := changed (Rule30.run (h.board r (u++a::v) w)) (p.tick+9) (p.site-1) d
    Cascade.Seen y (finish p (a::v)) (result r d (a::v)) (Cascade.lastTape r w) := by
  have k := h.visit r u (a::v) w e
  dsimp only [path] at k
  rw [safe] at q
  dsimp only [finish,result]
  exact continueSeen (a.room _) (swap (last h.valid u) k q.1) q.2

theorem intervention (h : Reader α) (r : α → Bool) (u v : Series α) (a : Instruction α)
    (d : Bool) (e : safe r (h.choice r) u) (q : safe r d (a::v)) (k : Nat) :
    let p := finish h.point u
    let y := changed (Rule30.run (h.board r (u++a::v) [])) (p.tick+9) (p.site-1) d
    let t := finish p (a::v)
    y (t.tick+4008*(k+1)+2499) (t.site-1842*↑(k+1:Nat)-1049)=result r d (a::v) :=
  (h.force r u v [] a d e q).report (last (last h.valid u) (a::v)) k

end Reader

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
