import Rule30.LampStopCarrier29RimQuarterDuetBridgeSignature

/-! A physical unary program on the outgoing line. Every prefix
exposes a canonical signal. The next operation reads that signal and its
own two-bit operand on the same orbit. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Line
open Rearm (West)

def compile : List Command → Program
  | [] => []
  | c::cs => block c ++ compile cs

def eval : List Command → Bool → Bool
  | [],b => b
  | c::cs,b => eval cs (runCmd c b)

def load (cs : List Command) (s : RingScan.Tape) := line (compile cs) s

structure Active (x : Row) (n : Nat) (b : Bool) (s : RingScan.Tape) : Prop where
  token : Shows x n (signal b)
  west : West x n=s

variable {x : Row} {n r : Nat} {s : RingScan.Tape} {b : Bool} {cs u v : List Command}

theorem size (cs : List Command) : (compile cs).length=88*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [compile,List.length_append,clock,ih,List.length_cons];omega

theorem compose (u v : List Command) (s : RingScan.Tape) :
    load (u++v) s=load u (load v s) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    unfold load at *
    rw [List.cons_append,compile,append,ih,compile,append]

theorem acts (cs : List Command) (b : Bool) :
    travel (compile cs) (signal b)=signal (eval cs b) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => rw [compile,add,mapped,ih,eval]

theorem Active.execute (h : Active x n b (load cs s)) :
    Active (frame x (88*cs.length)) (n+176*cs.length) (eval cs b) s := by
  have e := reaches (f:=compile cs) h.token h.west
  rw [acts,size,show 2*(88*cs.length)=176*cs.length by omega] at e
  exact ⟨e.1,e.2⟩

theorem Active.prefixRun (h : Active x n b (load (u++v) s)) :
    Active (frame x (88*u.length)) (n+176*u.length) (eval u b) (load v s) := by
  rw [compose] at h
  exact h.execute

def operand (c : Command) : Tap.Digit := (block c).head?.getD (false,false)

theorem Active.first {c : Command} (h : Active x n b (load (c::cs) s)) :
    Tap.atRay x n=operand c ∧
    Tap.number (Tap.atRay (frame x 1) n)=Tap.pulse b (Tap.number (operand c)) := by
  have e : trit x n 0=if b then hot else warm := by
    have l : 0<(signal b).length := by rw [(leading b).1];decide
    exact (h.token 0 l).trans ((leading b).2 l)
  have a : Tap.atRay x n=operand c := by
    have g := h.west
    rw [load,compile,append] at g
    have k : block c=operand c::(block c).tail := by
      rcases c with ⟨d,f⟩
      cases d <;> cases f <;> rfl
    rw [k] at g
    exact (fresh g).1
  refine ⟨a,?_⟩
  rw [Tap.step,e,a]
  generalize operand c=p
  rcases p with ⟨d,f⟩
  cases b <;> cases d <;> cases f <;>
    decide +kernel

/-- Both diagnostics pass through this same adapter. -/
theorem start (a : Tap.Working x n r b)
    (w : West (frame x 8) (n+11)=line header s) (stamp force : Bool) :
    Active (frame (Mediator.atHigh x n stamp force) 84) (n+179)
      (decide (0<r) ^^ stamp ^^ force) s := by
  have z := (Mediator.signal a stamp force).2
  have g : Shows (Mediator.atHigh x n stamp force) (n+11)
      (fragment (decide (0<r)) stamp force) := by
    intro i l
    unfold fragment at l ⊢
    rw [List.getElem_take]
    exact z i (by rw [List.length_take] at l;omega)
  have h := reaches g ((Mediator.west a stamp force).trans w)
  rw [loaded,show header.length=84 from rfl] at h
  exact ⟨h.1,h.2⟩

end Adjust.Quarter.Duet.Bridge.Line
end Rule30.LampStop.Carrier29.Rim
