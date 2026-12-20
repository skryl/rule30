import Rule30.GridRevisitVisitQuadPulseBeatMeet

/-!
The pulse count at a fixed ray grows by exactly nine per gain word. All 26 trits after those pulses are forced, well beyond the eleven-trit low marker.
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

namespace Quad.Pulse.Beat.Toggle.Meet
open Ruler (frame)
open Three (East western)
open Field.Machine (Fixed.supply Fixed.start)
open Twin.Stage

def Front (x : Row) (r i : Nat) (b : Bool) :=
  East x 4 ∧ Shows x r ((stack i).reverse ++ tag b) ∧ drop (western x) r=Wake.stock

variable {x : Row} {r i : Nat} {b : Bool} {u v : Trace}

theorem take (f : Shows x r (u++v)) : Shows x r u := by
  intro t l
  have e := f t (by simp;omega)
  rw [List.getElem_append_left l] at e
  exact e

theorem skip (f : Shows x r (u++v)) :
    Shows (frame x u.length) r v := by
  intro t l
  have e := f (u.length+t) (by simp;omega)
  simp only [List.getElem_append_right (show u.length≤u.length+t by omega),Nat.add_sub_cancel_left] at e
  rw [trit,←Ruler.add]
  exact e

theorem Front.advance (a : Front x r i b) (hr : 2≤r) :
    Front x (r+152) (i+9) true := by
  let j := i+5
  let n := 16+56*j
  let y := Fixed.supply j false (western x)
  obtain ⟨h,q⟩ := Fixed.start j false (western x)
  have len : (tag b).length=26 := by cases b <;> rfl
  have f := collect a.1 h.pulses q a.2.1 hr (by
    rw [List.length_append,List.length_reverse,stack,train_size,len]
    unfold j;omega)
  obtain ⟨g,z⟩ := Live.split f
  rw [At,stack,train_size] at g
  rw [stack,train_size] at z
  have v : Distance y (n+r) i := g
  have d : drop y (n+r)=prefixTape Wake.gain Wake.stock := by
    rw [Rec.split,←Wake.copies]
    exact (congrArg (fun y => drop y r) q).trans a.2.2
  have t := v.stock d (prepend _ Wake.stable)
  obtain ⟨⟨m,_⟩,u⟩ := carried b (by omega) ⟨z⟩ t Wake.stable
  have p : Distance y (n+r+Field.width Wake.gain) (i+9) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,u,
      Field.across v t,Nat.add_comm i 9,append_train]
  refine ⟨a.1,?_,Field.endStock (w:=Wake.gain) (by rw [←Wake.copies];exact a.2.2)⟩
  apply expose a.1 h.pulses q _ (by omega)
  · rw [List.length_append,List.length_reverse,stack,train_size,show (tag true).length=26 by rfl]
    unfold j;omega
  rw [←Nat.add_assoc]
  apply p.future.join
  rw [List.length_reverse,stack,train_size,Nat.mul_add,steps_add]
  exact m.future

theorem beginHere : Front (runFrom false) 36 0 false := by
  obtain ⟨v,w⟩ := panel_ok false Wake.stock
  obtain ⟨q,p⟩ := v.shadows 3
  have f := expose v.1 q.1.pulses p (pulse (i:=1) (by decide) q) (by decide)
    (by rw [length];decide)
  rw [show wave false=coldStart++(wave false).drop 26 by rfl] at f
  exact ⟨v.1,take f,w⟩

theorem beyond (m : Nat) : Front (runFrom false) (port (m+1)) (9*(m+1)) true := by
  induction m with
  | zero => exact beginHere.advance (by decide)
  | succ m ih =>
    rw [show port (m+1+1)=port (m+1)+152 by unfold port;omega,Nat.mul_succ 9 (m+1)]
    exact ih.advance (by unfold port;omega)

end Quad.Pulse.Beat.Toggle.Meet

end Rule30.Grid.Revisit.Visit
