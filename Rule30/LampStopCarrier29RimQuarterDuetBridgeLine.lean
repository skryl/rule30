import Rule30.LampStopCarrier29RimQuarterDuetBridgeTap

/-! Program a register-to-register connection. Each pair reads a
fresh two-bit operand, performs one arithmetic operation and sends the
result to the next pair one tick later. The operands can be chosen
independently of the incoming trace. The western continuation is exact. -/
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

namespace Adjust.Quarter.Duet.Bridge
namespace Line
open Rearm (West)
open Tap (atRay tick Digit)

def emit (p : Digit) := Growth.triple p.1 p.2

def drive (p : Digit) : Trace → Trace
  | [] => []
  | q::v => emit (Tap.tick p q)::drive (Tap.tick p q) v

abbrev Program := List Digit

def travel : Program → Trace → Trace
  | [],v => v
  | p::ps,v => travel ps (drive p v)

def line : Program → RingScan.Tape → RingScan.Tape
  | [],s => s
  | p::ps,s => Rearm.prep (Tap.number p) 2 [emit p] (line ps s)

variable {x : Row} {n : Nat} {s : RingScan.Tape} {p : Digit} {v : Trace} {f : Program}

theorem add (u w : Program) (v : Trace) :
    travel (u++w) v=travel w (travel u v) := by
  induction u generalizing v with
  | nil => rw [List.nil_append,travel]
  | cons p u ih => rw [List.cons_append,travel,ih,travel]

theorem append (u w : Program) (s : RingScan.Tape) :
    line (u++w) s=line u (line w s) := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,line,ih,line]

theorem output (x : Row) (n : Nat) :
    trit x (n+2) 0=emit (atRay x n) := by
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show 2-↑(n+2:Nat)=(-↑n:Int) by omega,
    show 1-↑(n+2:Nat)=(-↑(n+1:Nat):Int) by omega]
  rfl

theorem relay (h : Shows x n v) (e : atRay x n=p) :
    Shows (frame x 1) (n+2) (drive p v) := by
  induction v generalizing x p with
  | nil => intro i l;rw [drive] at l;contradiction
  | cons q v ih =>
    have g : atRay (frame x 1) n=Tap.tick p q := by
      rw [Tap.step,e,h 0 (by simp)]
      rfl
    have a : Shows (frame x 1) n v := by
      intro i l
      have f := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at f
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact f
    rw [drive]
    intro t l
    cases t with
    | zero => rw [output,g,List.getElem_cons_zero]
    | succ t =>
      rw [List.getElem_cons_succ]
      have f := ih a g t (by simp at l;omega)
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm 1] at f
      exact f

theorem fresh (w : West x n=line (p::f) s) :
    atRay x n=p ∧ West (frame x 1) (n+2)=line f s := by
  have a (j : Nat) (l : j<2) : x (-↑(n+j:Nat))=(Tap.number p).testBit j := by
    change West x n j=_
    rw [w,line,Rearm.prep,Rec.concat,if_pos l]
  have e : atRay x n=p := by
    rw [atRay,show x (-↑n)=(Tap.number p).testBit 0 from a 0 (by decide),a 1 (by decide)]
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> decide
  refine ⟨e,?_⟩
  have h : Shows x (n+2) [emit p] := by
    intro i l
    have z : i=0 := by simp at l;omega
    subst i
    rw [output,e]
    rfl
  exact Rearm.release (by omega) h (Rearm.farther w)

theorem reaches (h : Shows x n v) (w : West x n=line f s) :
    Shows (frame x f.length) (n+2*f.length) (travel f v) ∧
    West (frame x f.length) (n+2*f.length)=s := by
  induction f generalizing x n v with
  | nil =>
    rw [List.length_nil,Ruler.origin,Nat.mul_zero,Nat.add_zero,travel]
    exact ⟨h,w⟩
  | cons p f ih =>
    obtain ⟨a,e⟩ := fresh w
    have g := ih (relay h a) e
    rw [←Ruler.add,Nat.add_comm 1] at g
    rw [travel,List.length_cons,show n+2*(f.length+1)=n+2+2*f.length by omega]
    exact g

theorem pulses (h : Shows x n v) (u : Program) (w : West x n=line (u++p::f) s) :
    let y := frame x u.length
    let m := n+2*u.length
    Shows y m (travel u v) ∧ atRay y m=p ∧
    atRay (frame y 1) m=Tap.tick p (trit y m 0) := by
  rw [append] at w
  obtain ⟨g,k⟩ := reaches h w
  have e := (fresh k).1
  exact ⟨g,e,by rw [Tap.step,e]⟩

end Line
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
