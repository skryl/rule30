import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeTail

/-!
Both paths run to completion after the finite tests. The readout
on periodic stock lasts forever at the same coordinates on the
original orbit and the separate single-intervention trajectory.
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

theorem finish_append (p : Point) (u v : Program α) :
    finish p (u++v)=finish (finish p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons w u ih => rw [List.cons_append,finish,finish,ih]

theorem result_append (r : α → Bool) (b : Bool) (u v : Program α) :
    result r b (u++v)=result r (result r b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons w u ih => rw [List.cons_append,result,result,ih]

namespace Header

theorem endAt (h : Header α) (r : α → Bool) (u : Program α) (w : Block α)
    (e : safe r (h.choice r) u) :
    Seen (Rule30.run (h.board r u w)) (finish h.point u) (result r (h.choice r) u)
      (lastTape r w) :=
  ⟨_,natural _ _,(h.boot r u w).follow h.valid e⟩

theorem last (h : Header α) (r : α → Bool) (u : Program α) (w : Block α)
    (e : safe r (h.choice r) u) :
    let p := finish h.point u
    Rule30.run (h.board r u w) (p.tick+9) (p.site-1)=result r (h.choice r) u :=
  (h.endAt _ _ _ e).read

theorem terminal (h : Header α) (r : α → Bool) (u v : Program α) (w a : Block α)
    (d : Bool) (e : safe r (h.choice r) u) (q : safe r d (a::v)) :
    let p := finish h.point u
    let y := changed (Rule30.run (h.board r (u++a::v) w)) (p.tick+9) (p.site-1) d
    Seen y (finish h.point (u++a::v)) (result r d (a::v)) (lastTape r w) := by
  rw [safe] at q
  rw [finish_append,finish,result]
  exact (h.force r u v w a d e q.1).follow (Point.after _ a) q.2

theorem report (h : Header α) (r : α → Bool) (u : Program α)
    (e : safe r (h.choice r) u) (k : Nat) :
    let p := finish h.point u
    Rule30.run (h.board r u []) (p.tick+4008*(k+1)+2499)
      (p.site-1842*↑(k+1:Nat)-1049)=result r (h.choice r) u :=
  (h.endAt _ _ _ e).report (Point.last h.valid u) k

theorem intervention (h : Header α) (r : α → Bool) (u v : Program α) (a : Block α)
    (d : Bool) (e : safe r (h.choice r) u) (q : safe r d (a::v)) (k : Nat) :
    let p := finish h.point u
    let y := changed (Rule30.run (h.board r (u++a::v) [])) (p.tick+9) (p.site-1) d
    let t := finish h.point (u++a::v)
    y (t.tick+4008*(k+1)+2499) (t.site-1842*↑(k+1:Nat)-1049)=result r d (a::v) :=
  (h.terminal _ _ _ _ _ _ e q).report (Point.last h.valid _) k

end Header

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
