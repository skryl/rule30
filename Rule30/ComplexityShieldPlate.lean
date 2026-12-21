import Rule30.ComplexityShield
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowLiteral
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPort

/-! A spacer consumes a preparation of arbitrary contents and known
length, and leaves the original register bit and pulse count in the
forward direction. It uses only copies of the fourteen-ray tile. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Shield
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 3600000

variable {x s : Tape} {n i j k : Nat} {u v : Trace}
open Pair.Trio.Logic Store Flow Machine.Fixed
variable {b : Bool}

theorem preloadSize (k : Nat) : Prefix (preload k) (56*k) := by
  induction k with
  | zero => exact append []
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (56*k) 56]
    exact (prefixLength Select.finish).thenDo ih

theorem first (u : Trace) (s : Tape) (m : Nat) :
    walk u (Rec.concat (raw false).testBit 14 s) (14+m)=walk (pass u) s m := by
  rw [Half.Wiring.splitWalk (fixed _ _)]
  have h : walk u (Rec.concat (raw false).testBit 14 empty) 14 = pass u := by
    exact Profile.cover (fun _ l => if_pos l) _
  rw [h]

theorem advance (u : Trace) (s : Tape) (k : Nat) :
    walk u (preload k s) (56*k)=clean (4*k) u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ 56,show 56*k+56=14+(14+(14+(14+56*k))) by omega]
    simp only [preload,Select.finish,prefixTape,show extent false=14 by rfl]
    rw [first,first,first,first,ih,Nat.mul_succ 4,Nat.add_comm (4*k),total]
    rfl

def barrier (k : Nat) (s : Tape) := preload (3*k) (reserve (9*k) s)
def wall (u : Trace) (k : Nat) :=
  Aligned.preimage (preload (3*k)) (56*(3*k)) u

theorem wallSize (u : Trace) (k : Nat) : Prefix (wall u k) (168*k) := by
  rw [show 168*k=56*(3*k) by omega]
  exact Aligned.fixedInverse (preloadSize _) _

theorem isolate (h : u.length=12*k) (s : Tape) :
    Repeat.unscan u (barrier k s)=wall u k (reserve (10*k) s) := by
  rw [barrier,Aligned.stageInverse _ (56*(3*k)),advance,
    show 4*(3*k)=12*k by omega,clock k u h, reserve,reserve,Aligned.consecutive]
  rw [stack,stack,←append_train,show 9*k+k=10*k by omega]
  rfl

theorem repair (k : Nat) (hn : 2≤n) (h : Running x n i b) (d : drop x n=barrier k s) :
    Running (steps x (108*k)) (n+168*k) i b ∧ drop (steps x (108*k)) (n+168*k)=s := by
  obtain ⟨a,z⟩ := add3 (3*k) hn h d
  rw [show i+3*(3*k)=9*k+i by omega,show 56*(3*k)=168*k by omega] at a
  rw [show 56*(3*k)=168*k by omega] at z
  rw [show 108*k=12*(9*k) by omega]
  refine ⟨a.delay,?_⟩
  have p : trace (steps x (12*(9*k))) (n+168*k) (12*(9*k))=stack (9*k) :=
    a.pulses.split.1
  rw [Repeat.before,p,z,reserve,Repeat.packed]

end Field.Shield
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
