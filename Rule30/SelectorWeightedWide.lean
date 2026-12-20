import Rule30.SelectorWeightedQuery
import Rule30.BobbinLogicTailBoundaryPulseTableWide

/-!
The sixteen-entry family uses one finite 7254-site installation per
program. The theorem accepts a certificate. Parity has a complete
kernel certificate here. Full four-input coverage has a separate
exhaustive native replay.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

namespace ROM
open Echo.Post.Lookup

def large (v : Nat) (a : Tape) :=
  finite (digits 1 4) a (Wide.load v (fun _ => false)) 2083

theorem sixteen {f v : Nat} (c : Wide.checks f v=true) (a : Fin 16) :
    run (large v a.val.testBit) 4842 (-2411)=f.testBit a.val := by
  have q : total (digits 1 4) a.val.testBit=a.val := (binary 1 4 _ a.isLt).trans (Nat.one_mul _)
  have l : total (digits 1 4) a.val.testBit<16 := by rw [q];exact a.isLt
  exact (connect (s:=fun _ => false) c l).trans (congrArg f.testBit q)

theorem parity (a : Fin 16) :
    run (large 57783200 a.val.testBit) 4842 (-2411)=
      (a.val.testBit 0 ^^ a.val.testBit 1 ^^ a.val.testBit 2 ^^ a.val.testBit 3) := by
  rw [sixteen Wide.parity]
  revert a
  decide

theorem fixed (v : Nat) (p : Int) :
    Wire (wire (digits 1 4) p) (fun a=>large v a p) :=
  fixedWire _ _ _ _

theorem finiteLarge (v : Nat) (a : Tape) {p : Int} (h : p < -7253 ∨ 0<p) :
    large v a p=false := blank _ _ _ _ h

end ROM
end Rule30.Selector.Weighted
