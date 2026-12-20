import Rule30.GridRevisitVisitQuadPulseBeatMeetEcho
import Rule30.GridRevisitVisitQuadPulseBeatMeetConvert

/-!
Conditional decrement on an unbounded pulse register. All positive inputs subtract one group and preserve the full following tape. Underflow keeps zero and switches the marker. In that branch the next tape is altered by a fixed 48-trit history.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
open Twin.Stage

def delay (s : Tape) := prefixTape route (reserve 18 s)
def subtract (s : Tape) := Reset.setup (delay s)
def change (s : Tape) := fillTrace first.reverse (reserve 4 s)
def suffix (i : Nat) (s : Tape) := if i=0 then change s else s

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem issue (hn : 2≤n) (h : Future x n ((stack i).reverse++fence)) (d : drop x n=delay s) :
    Distance x (n+278) (14+i) ∧ Future (steps x (12*(14+i))) (n+278) pair := by
  obtain ⟨p,z⟩ := Live.split h
  rw [At,stack,train_size] at p
  rw [stack,train_size] at z
  have t : drop (steps x (12*i)) n=prefixTape route (fillTrace (stack i) (reserve 18 s)) := by
    rw [Repeat.before,p,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet twin hn ⟨z⟩ t
  rw [←length,Nat.add_comm 14 i]
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,Field.across p t,Nat.add_comm i 14,append_train]
  rw [Nat.mul_add,steps_add];exact y.future

theorem active (hn : 2≤n) (h : Future x n ((stack (4*(i+1))).reverse++fence))
    (d : drop x n=delay s) :
    Running (steps x 216) (n+278) (4*i) true ∧ drop (steps x 216) (n+278)=s := by
  obtain ⟨p,z⟩ := issue hn h d
  rw [show 14+4*(i+1)=18+4*i by omega] at p z
  have g : Running x (n+278) (18+4*i) true := by
    refine ⟨p,⟨?_⟩⟩
    rw [show pair=Field.register true++pair.drop 12 by rfl] at z
    apply gathered
    intro t l
    have e := sample z (t:=t) (by simp;omega)
    rw [List.getElem_append_left l] at e
    exact e
  have e : drop x (n+278)=reserve 18 s := by rw [←length];exact Field.endStock d
  have a : trace (steps x 216) (n+278) 216=stack 18 := p.split.1
  exact ⟨g.delay,by rw [Repeat.before,a,e,reserve,Repeat.packed]⟩

theorem under (hn : 2≤n) (h : Future x n fence) (d : drop x n=delay s) :
    Running (steps x 216) (n+278) 0 false ∧ drop (steps x 216) (n+278)=change s := by
  obtain ⟨p,z⟩ := issue (i:=0) hn h d
  have u : trace (steps x 168) (n+278) 168=stack 14 := p
  have e : drop x (n+278)=reserve 18 s := by rw [←length];exact Field.endStock d
  have v : drop (steps x 168) (n+278)=reserve 4 s := by
    have a : reserve 18 s=reserve 14 (reserve 4 s) := by
      rw [reserve,reserve,reserve,stack,show 18=4+14 by rfl,append_train]
      rfl
    rw [Repeat.before,u,e,a,reserve,Repeat.packed]
  obtain ⟨q,f⟩ := Live.split (u:=first.reverse) (a:=last)
    (by rw [List.reverse_reverse];exact z)
  have g : trace (steps (steps x 168) 48) (n+278) 48=first.reverse := q
  rw [show 216=168+48 by rfl,steps_add]
  refine ⟨⟨rfl,⟨?_⟩⟩,by rw [Repeat.before,g,v];rfl⟩
  have l : Future (steps (steps x 168) 48) (n+278) (Field.register false++last.drop 11) := f
  apply gathered
  intro t w
  have b := sample l (t:=t) (by simp;omega)
  rw [List.getElem_append_left w] at b
  exact b

theorem dec (hn : 2≤n) (h : Running x n (4*i) b) (d : drop x n=subtract s) :
    Running (steps x 456) (n+632) (4*(i-1)) (decide (0<i)) ∧
    drop (steps x 456) (n+632)=suffix i s := by
  obtain ⟨p,g⟩ := Reset.convert (s:=delay s) hn h d
  rw [show 456=240+216 by rfl,steps_add,show n+632=n+354+278 by omega]
  cases i with
  | zero => exact under (by omega) p g
  | succ i =>
    rw [decide_eq_true (by omega : 0<i+1),suffix,if_neg (by omega)]
    exact active (by omega) p g

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo

end Rule30.Grid.Revisit.Visit
