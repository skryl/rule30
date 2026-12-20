import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitchRun
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioRecover
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioEcho

/-!
An autonomous selectable clamp. With the clear command the full input count returns. With the set command any positive count becomes one, while zero stays zero in a distinct mode. The next field recovers a conventional carry from this mode and returns the same arbitrary continuation.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch
open Twin.Stage
open Field.Pair (Trio.Recover.load)

def number (b : Bool) (i : Nat) := if b then min i 1 else i
def mode (b : Bool) (i : Nat) := if b && (i==0) then omega3 else fence
def result (b : Bool) (i : Nat) := (stack (4*number b i)).reverse++mode b i
def setup (b : Bool) (s : Tape) := Switch.load b (Field.Pair.Trio.Recover.load s)

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem pin (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (d : drop x n=Switch.load b s) : steps x 216 (n+278)=(b ^^ decide (i=0)) := by
  have e : data b s 0=b := by cases b <;> rfl
  cases i with
  | zero =>
    have a := congrFun (under (s:=data b s) hn h d).2 0
    rw [drop,Nat.add_zero,Field.Pair.Trio.Words.complement,e] at a
    simpa using a
  | succ i =>
    have a := congrFun (active (s:=data b s) hn h d).2 0
    rw [drop,Nat.add_zero,e] at a
    simpa using a

theorem run (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (d : drop x n=Switch.load b s) :
    Future (steps x 408) (n+632) (result b i) ∧ drop (steps x 408) (n+632)=s := by
  cases b with
  | false => exact Keep.recover hn h (d.trans (plain s))
  | true =>
    rw [show 408=216+192 by rfl,steps_add,show n+632=n+278+354 by omega]
    cases i with
    | zero =>
      obtain ⟨q,k⟩ := under (s:=data true s) hn h d
      rw [alter] at k
      exact zero (by omega) q k
    | succ i =>
      obtain ⟨q,k⟩ := active (s:=data true s) hn h d
      rw [show result true (i+1)=(stack 4).reverse++fence by
          simp only [result,number,mode,if_true,Nat.min_eq_right (show 1≤i+1 by omega)];rfl]
      exact positive (by omega) q k

theorem recover (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (d : drop x n=setup true s) :
    Running (steps x 720) (n+1058) 0 (decide (0<i)) ∧ drop (steps x 720) (n+1058)=s := by
  obtain ⟨q,k⟩ := run (b:=true) (s:=Field.Pair.Trio.Recover.load s) hn h d
  rw [show 720=408+312 by rfl,steps_add,show n+1058=n+632+426 by omega]
  cases i with
  | zero => exact Field.Pair.Trio.Recover.low (by omega) q k
  | succ i =>
    rw [show result true (i+1)=(stack 4).reverse++fence by
          simp only [result,number,mode,if_true,Nat.min_eq_right (show 1≤i+1 by omega)];rfl] at q
    rw [decide_eq_true (by omega : 0<i+1)]
    exact Field.Pair.Trio.Recover.high (i:=0) (by omega) q k

theorem advance (hn : 2≤n) (h : Future x n ((stack (4*(i+1))).reverse++fence))
    (d : drop x n=setup false s) :
    Running (steps x 720) (n+1058) (4*i) true ∧ drop (steps x 720) (n+1058)=s := by
  obtain ⟨q,k⟩ := run (b:=false) (s:=Field.Pair.Trio.Recover.load s) hn h d
  rw [show 720=408+312 by rfl,steps_add,show n+1058=n+632+426 by omega]
  exact Field.Pair.Trio.Recover.high (by omega) q k

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch

end Rule30.Grid.Revisit.Visit
