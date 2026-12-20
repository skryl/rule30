import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioChoose
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverFast
import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Connect arbitrary conditional production to the Echo receiver.
The output count saturates at zero. On underflow the first
unused ray flips and the remaining tape is transformed as well.
The theorem keeps this whole branch-dependent suffix.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Words
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

variable {u v : Nat} {t : Bool}

def spend (r u v : Nat) (t : Bool) (s : Tape) :=
  setup (word r u v t) (periods (r+u+v)+4) s

theorem legal (hn : 2≤n) (h : Running x n (4*i) b) (d : drop x n=spend r u v t s)
    (l : 0<i+select u v b) :
    Running (steps x (duration (r+u+v)+48)) (n+rays (r+u+v))
      (4*(i+select u v b-1)) (b ^^ t) ∧
    drop (steps x (duration (r+u+v)+48)) (n+rays (r+u+v))=s := by
  have f : 4*i+total (word r u v t) (mode b)=periods (r+u+v)+4+4*(i+select u v b-1) := by
    rw [(computed _ _ _ _ _).2]
    omega
  rw [spend] at d
  have a := receive hn (connector.mpr h) d f
  rw [length,(computed _ _ _ _ _).1,connector,Nat.mul_add 12 _ 4] at a
  exact a

theorem complement (s : Tape) : Echo.change s 0=(!s 0) := by
  have f : ∀b : Bool,fillTrace Echo.first.reverse (fun _ => b) 0=(!b) := by decide +kernel
  have e (i : Nat) (l : i<1) : reserve 4 s i=s 0 := by
    rw [show i=0 by omega,Five.Lever.Fast.front]
  exact (fillLocalMany (y:=fun _ => s 0) e Echo.first.reverse 0 (by decide)).trans (f _)

def gate (r u v : Nat) (t : Bool) (s : Tape) := choose r u v t (Echo.subtract s)
def period (m : Nat) := duration m+456
def span (m : Nat) := rays m+632

theorem totalStep (hn : 2≤n) (h : Running x n (4*i) b) (d : drop x n=gate r u v t s) :
    let j := i+select u v b
    let y := steps x (period (r+u+v))
    let p := n+span (r+u+v)
    Running y p (4*(j-1)) (decide (0<j)) ∧
    drop y p=Echo.suffix j s ∧ y p=(s 0 ^^ decide (j=0)) := by
  rw [gate] at d
  obtain ⟨q,e⟩ := act hn h d
  obtain ⟨g,a⟩ := Echo.dec (by omega) q e
  dsimp only
  rw [period,span,steps_add,←Nat.add_assoc n]
  refine ⟨g,a,?_⟩
  have l := congrFun a 0
  rw [drop,Nat.add_zero,Echo.suffix] at l
  rw [l]
  split
  · rename_i z
    rw [complement,decide_eq_true z,Bool.xor_true]
  · rename_i z
    rw [decide_eq_false z,Bool.xor_false]

theorem underflow (hn : 2≤n) (h : Running x n (4*i) b) (d : drop x n=gate r u v t s)
    (low : s 0=false) :
    steps x (period (r+u+v)) (n+span (r+u+v))=decide (i+select u v b=0) := by
  have a := (totalStep hn h d).2.2
  simpa only [low,Bool.false_xor] using a

end Words

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
