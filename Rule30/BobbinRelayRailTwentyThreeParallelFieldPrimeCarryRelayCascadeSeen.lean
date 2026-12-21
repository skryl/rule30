import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeLayout

/-!
Read any generated control on the natural orbit. A distinct
diagnostic can set that one cell to either value, after which the
whole next arithmetic block and zero test follow the ordinary rule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def Seen (z : Nat → Row) (p : Point) (b : Bool) (s : Tape) :=
  ∃x,Frames z p.tick x ∧ AtPoint x p b s

variable {z : Nat → Row} {p : Point} {w : Block α} {u : Program α} {r : α → Bool}

theorem Seen.read (h : Seen z p b s) : z (p.tick+9) (p.site-1)=b := by
  obtain ⟨_,f,g⟩ := h
  rw [show p.site-1=↑(p.tick+9:Nat)-↑(p.wall+10:Nat) by unfold Point.site;omega,f]
  exact g.control

theorem Seen.walk (e : p.valid) (h : Seen z p b (p.step r w s)) (q : legal r b w) :
    Seen z (p.advance w) (output r b w) s := by
  obtain ⟨_,f,g⟩ := h
  have k := f.next (168+p.lag w)
  rw [Point.time e w] at k
  exact ⟨_,k,g.walk e.1 q⟩

theorem Seen.follow (e : p.valid) (h : Seen z p b (path r p u s)) (q : safe r b u) :
    Seen z (finish p u) (result r b u) s := by
  induction u generalizing b p with
  | nil => exact h
  | cons w u ih =>
    rw [path] at h
    rw [safe] at q
    exact ih (p.after w) (h.walk e q.1) q.2

theorem AtPoint.swap (e : p.valid)
    (h : AtPoint (steps x p.tick) p b (p.step r w s)) (q : legal r d w) :
    Seen (changed (Rule30.run (RingScan.row x)) (p.tick+9) (p.site-1) d)
      (p.advance w) (output r d w) s := by
  have k := (edit x (p.tick+9) p.wall d).next (159+p.lag w)
  rw [show (↑(p.tick+9:Nat):Int)-↑(p.wall+10:Nat)=p.site-1 by unfold Point.site;omega,
      steps_add x p.tick 9,show p.tick+9+(159+p.lag w)=(p.advance w).tick by
        have t := Point.time e w;omega] at k
  exact ⟨_,k,h.force e.1 q⟩

namespace Header

theorem read (h : Header α) (r : α → Bool) (u v : Program α) (w : Block α)
    (e : safe r (h.choice r) u) :
    let p := finish h.point u
    Rule30.run (h.board r (u++v) w) (p.tick+9) (p.site-1)=result r (h.choice r) u := by
  exact Seen.read ⟨_,natural _ _,h.visit r u v w e⟩

theorem force (h : Header α) (r : α → Bool) (u v : Program α) (w a : Block α)
    (d : Bool) (e : safe r (h.choice r) u) (q : legal r d a) :
    let p := finish h.point u
    let y := changed (Rule30.run (h.board r (u++a::v) w)) (p.tick+9) (p.site-1) d
    Seen y (p.advance a) (output r d a) (path r (p.advance a) v (lastTape r w)) := by
  have k := h.visit r u (a::v) w e
  dsimp only [path] at k
  exact k.swap (Point.last h.valid u) q

end Header

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
