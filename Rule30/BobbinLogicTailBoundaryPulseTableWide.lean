import Rule30.BobbinLogicTailBoundaryPulseTable

/-! A small checker for any of the four-bit certificates output
by tail_lookup.cpp.
Coverage of all 65,536 masks is a separate native enumeration. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Lookup
open TwentyThree.ArrayBit.Parallel.Ripple (history)



namespace Wide

def code (w : Nat) : Nat :=
  tailBits 89 0x1a7f87ffe0fbcfdfefe7e67 ||| (tailBits 26 w <<< 1642)
def checks (f w : Nat) := valid 2082 1272 16 f (code w)
def load (w : Nat) (s : Tape) := Rec.concat (code w).testBit 2084 s

variable {x s : Tape} {n i f w : Nat}

theorem query (c : checks f w=true) (hn : 2≤n) (hi : i<16)
    (q : Future x n ((stack i).reverse++fence)) (d : drop x n=load w s) :
    steps x 1478 (n+2083)=f.testBit i := by
  have u : Window x n (2082+2) (code w).testBit := (Stage.unpack d).1
  have z := verify (f:=f) hn hi q (r:=2082) (t:=1272) (w:=code w) c u
  rw [show 26+1272+12*(16-1)=1478 by rfl,show 2082+1=2083 by rfl] at z
  exact z


theorem parity : checks 0x6996 57783200=true := by decide +kernel

end Wide
end Lookup
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
