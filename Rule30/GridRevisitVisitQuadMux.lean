import Rule30.GridRevisitVisitQuadController

/-!
Two consecutive autonomous operations form a reversible multiplexer. A single intervention on D after its physical complement changes E after a further operation. The entire calculation recurs indefinitely from the same seven cells in the moving frame.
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

namespace Quad
open Ruler (frame)
open PairRegister (Data)
variable {x : Row} {k : Nat} {v w : Data} {b c d e : Bool}

def setD (x : Row) (a : Bool) : Row := fun z => if z= -40 then a else x z

theorem State.replaceD (h : State x k v w) (a : Bool) :
    State (setD x a) k v (a,w.2) := by
  refine ⟨⟨⟨?_,?_⟩,h.pair.data⟩,?_⟩
  · intro z l
    rw [setD,if_neg (by omega),h.pair.clock.east _ l]
  · intro r l
    rw [Three.western,setD,if_neg (by omega)]
    exact h.pair.clock.cells r l
  show (a,x (-41))=(a,w.2)
  exact congrArg (fun u => (a,u)) (congrArg Prod.snd h.data)

theorem State.toffoli (h : State x 2 (b,c) (false,e)) :
    high (frame x 98304)=(c,e ^^ (b && c)) :=
  h.next.data.trans (by cases b <;> cases c <;> cases e <;> decide)

theorem State.mux (h : State x 1 (b,c) (d,e)) :
    State (frame x 196608) 3 (!b,c) (d ^^ (!c),e ^^ (if b then d else c)) := by
  rw [show 196608=98304+98304 from rfl,Ruler.add]
  have g : op 2 (PairRegister.act 1 (b,c)) (op 1 (b,c) (d,e))=
      (d ^^ (!c),e ^^ (if b then d else c)) := by
    cases b <;> cases c <;> cases d <;> cases e <;> decide
  rw [←g]
  exact h.next.next

theorem State.useD (h : State x 1 (b,c) (d,e)) (a : Bool) :
    let y := frame x 98304
    PairRegister.pins y=(!b,c) ∧ high y=(!d,e ^^ (!d || b)) ∧
    high (frame (setD y a) 98304)=
      (a ^^ c,e ^^ (if b then d else c) ^^ (a ^^ !d)) := by
  refine ⟨h.next.pair.data,h.next.data.trans (by cases d <;> rfl),(h.next.replaceD a).next.data.trans ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem State.rounds (h : State x k v w) (j : Nat) :
    State (frame x (3145728*j)) k v w := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Ruler.origin] using h
  | succ j ih => rw [Nat.mul_succ,Ruler.add]; exact ih.restored

theorem repeated (h : State x 1 (b,c) (d,e)) (j : Nat) :
    let y := frame x (3145728*j)
    let z := frame y 196608
    (∀t,Three.fires (frame y t) ↔ t%98304=0) ∧
    PairRegister.pins y=(b,c) ∧ high y=(d,e) ∧
    PairRegister.pins z=(!b,c) ∧ high z=(d ^^ (!c),e ^^ (if b then d else c)) ∧
    (frame (setD (frame y 98304) d) 98304) (-41)=(!(z (-41))) := by
  have a := h.rounds j
  refine ⟨a.pair.exact,a.pair.data,a.data,a.mux.pair.data,a.mux.data,?_⟩
  have s := congrArg Prod.snd (a.useD d).2.2
  have t := congrArg Prod.snd a.mux.data
  simp only [high] at s t
  rw [s,t]
  simp

end Quad

end Rule30.Grid.Revisit.Visit
