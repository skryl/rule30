import Rule30.LampStopCarrier29RimQuarterDuetBridgeLiteralNand

/-! A fresh NAND consumes the raw output of each preceding
gate. An arbitrary finite list of operands follows the first two NANDs.
The two independent sources of control, the previous raw output and one
new literal, are both present at the next physical launch. -/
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

namespace Adjust.Quarter.Duet.Bridge.Binary.Nand
open Rearm (West)
open Double (one endAt)
open Rapid (bit)

def sequence : List Bool → RingScan.Tape → RingScan.Tape
  | [],s => s
  | d::ds,s => put d (sequence ds s)

def eval (ds : List Bool) (x : Bool) := ds.foldl one x
def store (ds : List Bool) (s : RingScan.Tape) := sequence ds (Line.terminal s)

variable {x : Row} {n : Nat} {s : RingScan.Tape} {a b c d : Bool} {ds u v : List Bool}

theorem append (u v : List Bool) (s : RingScan.Tape) :
    sequence (u++v) s=sequence u (sequence v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,sequence,ih,sequence]

theorem execute (e : West x n=sequence ds s) :
    bit (frame x (3*ds.length)) (n+6*ds.length)=eval ds (bit x n) ∧
    West (frame x (3*ds.length)) (n+6*ds.length)=s := by
  induction ds generalizing x n with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.add_zero,Ruler.origin]
    exact ⟨rfl,e⟩
  | cons b ds ih =>
    rw [sequence] at e
    obtain ⟨g,w⟩ := launch e
    have z := ih w
    rw [←Ruler.add,g] at z
    rw [List.length_cons,show 3*(ds.length+1)=3+3*ds.length by omega,
      show n+6*(ds.length+1)=n+6+6*ds.length by omega]
    exact z

theorem current (e : West x n=sequence (u++v) s) :
    bit (frame x (3*u.length)) (n+6*u.length)=eval u (bit x n) ∧
    West (frame x (3*u.length)) (n+6*u.length)=sequence v s := by
  rw [append] at e
  exact execute e

theorem next (e : West x n=sequence (d::ds) s) :
    let y := Sentry.flip x (n+2)
    x (-↑(n+2:Nat))=(!d) ∧
    bit (frame x 3) (n+6)=one (bit x n) d ∧
    bit (frame y 3) (n+6)=one (bit x n) (!d) ∧
    West (frame x 3) (n+6)=sequence ds s ∧ West (frame y 3) (n+6)=sequence ds s := by
  rw [sequence] at e
  obtain ⟨f,w⟩ := retune e
  obtain ⟨g,r⟩ := launch e
  obtain ⟨u,q⟩ := launch w
  rw [f] at u
  refine ⟨?_,g,u,r,q⟩
  change West x n 2=_
  rw [e,put,Rearm.prep,Rec.concat,if_pos (by decide)]
  cases d <;> decide

theorem circuit (h : 2≤n) (g : Double.input x n a b c)
    (e : West x n=Double.loaded (sequence (u++v) s)) :
    bit (frame x (12+3*u.length)) (n+6+6*u.length)=eval u (endAt a b c) ∧
    West (frame x (12+3*u.length)) (n+6+6*u.length)=sequence v s := by
  obtain ⟨f,w⟩ := Double.two h g e
  have z := current w
  rw [←Ruler.add,f] at z
  exact z

theorem decoded (e : West x n=store ds s) :
    Pair.Signal (frame x (3*ds.length+279)) (n+6*ds.length+438) 0 0
      (some (eval ds (bit x n))) ∧
    West (frame x (3*ds.length+279)) (n+6*ds.length+438)=s := by
  obtain ⟨g,w⟩ := execute (s:=Line.terminal s) e
  rw [←g,Ruler.add]
  exact Line.flag w

end Adjust.Quarter.Duet.Bridge.Binary.Nand
end Rule30.LampStop.Carrier29.Rim
