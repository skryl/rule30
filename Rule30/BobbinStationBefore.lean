import Rule30.BobbinStationHome
import Rule30.MovingLinkRewind

/-!
The incoming edge cannot fire the stationary alarm. Beyond 56 ticks
before the crossing the easternmost required one is still absent.
The remaining instants use a 96-bit inverse of the known leading edge.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Flight (Blank)
open Packet (Has agree)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def back (p q : Bool) : Nat → Nat
  | 0 => (word p q) >>> 6495
  | n+1 => MovingLink.Rewind.undo 96 (back p q n) false false

def scan (p q : Bool) (n : Nat) :=
  agree 40 (back p q n >>> n) (signal .erase false)

private theorem none : ∀ p q, ∀ i : Fin 56, scan p q (i.val+1)=false := by
  decide +kernel

variable {x : Row} {d : Nat} {p q : Bool}

theorem negative (h : Blank x (62-↑d)) (a : run x d=row p q)
    (n : Nat) (le : n≤d) :
    Has (run x (d-n)) (-33-↑n) 96 (back p q n) := by
  induction n with
  | zero =>
    rw [Nat.sub_zero,Int.natCast_zero,Int.sub_zero,a,back]
    intro i _
    rw [Nat.testBit_shiftRight,(entry p q).2]
    congr 1
    omega
  | succ n ih =>
    have g := ih (by omega)
    let v : Int := -33-↑(n+1:Nat)
    have z : Has (Rule30.step (run x (d-(n+1)))) (v+1) 96 (back p q n) := by
      rw [←run,show (d-(n+1)).succ=d-n by omega,show v+1= -33-↑n by unfold v;omega]
      exact g
    have f := MovingLink.Rewind.invert z
    rw [h.later (d-(n+1)) _ (by unfold v;omega),
      h.later (d-(n+1)) _ (by unfold v;omega)] at f
    rw [back]
    exact fun i hi => f i (by omega)

theorem early (h : Blank x (62-↑d)) (a : run x d=row p q)
    (t : Nat) (lt : t<d) : ¬Pair.detector.fires (run x t) := by
  intro z
  have v : Has (run x t) (-33) 40 (signal .erase false) := triggered.mp z
  have j : run x t 6=true := (v 39 (by decide)).symm
  by_cases u : d-t≤56
  · have g := negative h a (d-t) (by omega)
    rw [Nat.sub_sub_self (by omega : t≤d)] at g
    have w : Has (run x t) (-33) 40 (back p q (d-t) >>> (d-t)) := by
      intro i hi
      rw [Nat.testBit_shiftRight,g _ (by omega)]
      congr 1
      omega
    have r : scan p q (d-t)=true := matchBits w v
    have n := none p q ⟨d-t-1,by omega⟩
    dsimp only at n
    rw [show d-t-1+1=d-t by omega,r] at n
    contradiction
  rw [h.later t _ (by omega)] at j
  contradiction

end Rule30.Quad.Command.BobbinStation.Home
