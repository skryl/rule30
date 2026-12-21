import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionVisit

/-!
Read the actual control bit on the moving marker. Its position and
time differ from the nominal clock by the same signed displacement.
For legal nonnegative counts, a separate cell reports zero on the
nominal clock. This report does not feed the next instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store

variable {x a : Tape} {f : Code} {n j k t : Nat} {b : Bool} {r : Cursor}
  {v : Nat → Row} {z : Int}

theorem Contact.raw (h : Contact x n b f a j) (m : Frames v t x) (e : (t:Int)-↑n=z) :
    v (t+9) (z-1)=b := by
  rw [show z-1=↑(t+9:Nat)-↑(n+10:Nat) by omega,m]
  exact h.tap

theorem Contact.watch (hn : 2≤n) (h : Contact x n b f a j)
    (m : Frames v t x) (e : (t:Int)-↑n=z) (k : Nat) :
    let d := travel f a j b k
    v (t+d+9) (z+↑d-5850*↑k-1)=control f a j b k := by
  dsimp only
  exact (h.run hn k).raw (m.next _) (by omega)

theorem LiveAt.zero (hn : 2≤n) (h : LiveAt x n r f a j)
    (m : Frames v t x) (e : (t:Int)-↑n=z) :
    v (t+2499) (z-1049)=decide (r.count=0) := by
  rw [show z-1049=↑(t+2499:Nat)-↑(n+3548:Nat) by omega,m]
  exact h.probe hn

theorem LiveAt.read (h : LiveAt x n r f a j) (m : Frames v t x) (e : (t:Int)-↑n=z) :
    v (t+12*r.count+9) (z+12*↑r.count-1)=r.bit :=
  h.contact.raw (m.next _) (by omega)

/-- A single assignment at the current contact leads to all subsequent
control bits and all subsequent travel times prescribed by the program
with that one changed operand. No further assignments occur. -/
theorem intervention (hn : 2≤n) (h : Contact (steps x t) n b f a j)
    (e : (t:Int)-↑n=z) (u : Bool) (k : Nat) :
    let v := changed (Rule30.run (RingScan.row x)) (t+9) (z-1) u
    let d := next f a j u
    let r := travel f a (j+1) d k
    let s := lag f a j u
    v (t+9+s+r+9) (z+9+↑s-5850+↑r-5850*↑k-1)=control f a (j+1) d k := by
  dsimp only
  have p := (edit x (t+9) n u).next (lag f a j u)
  rw [show (↑(t+9:Nat):Int)-↑(n+10:Nat)=z-1 by omega,steps_add x t 9] at p
  exact (h.force hn u).watch (by omega) p
    (show (↑(t+9+lag f a j u:Nat):Int)-↑(n+5850:Nat)=z+9+↑(lag f a j u)-5850 by omega) k

end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
