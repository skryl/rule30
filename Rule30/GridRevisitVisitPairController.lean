import Rule30.GridRevisitVisitPairRun

/-!
The live command phase and the data pair run indefinitely. On entry into phase 7 the first data bit written in phase 6 controls whether the second flips.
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

namespace PairRegister
open Ruler (frame)
variable {x : Row} {k : Nat} {v : Data}

def runData (k : Nat) (v : Data) : Nat → Data
  | 0 => v
  | j+1 => act (k+j) (runData k v j)

theorem State.cycles (h : State x k v) (j : Nat) :
    State (frame x (98304*j)) (k+j) (runData k v j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,Nat.add_zero,runData] using h
  | succ j ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact ih.next

theorem State.exact (h : State x k v) (t : Nat) :
    Three.fires (frame x t) ↔ t%98304=0 := h.clock.exact t

theorem State.shows (h : State x k v) (j : Nat) :
    let y := frame x (98304*j)
    Three.Shows y (k+j) ∧ Three.Shows (frame y 5) (k+j+1) ∧
    pins y=runData k v j := by
  have e := h.cycles j
  exact ⟨e.clock.showing,e.clock.finish.showing,e.data⟩

def setB (x : Row) (b : Bool) : Row := fun p => if p= -38 then b else x p

theorem State.switch (h : State x k v) (b : Bool) :
    State (setB x b) k (b,v.2) := by
  constructor
  · constructor
    · intro z l
      rw [setB,if_neg (by omega),h.clock.east _ l]
    intro r l
    rw [Three.western,setB,if_neg (by omega)]
    exact h.clock.cells r l
  show (b,x (-39))=(b,v.2)
  exact congrArg (fun c => (b,c)) (congrArg Prod.snd h.data)

theorem gated {b c : Bool} (h : State x 6 (b,c)) (a : Bool) :
    let y := frame x 98304
    pins y=(!b,!c) ∧ pins (frame y 98304)=(!b,c ^^ b) ∧
    pins (frame (setB y a) 98304)=(a,(!c) ^^ a) := by
  refine ⟨h.next.data,?_,(h.next.switch a).next.data⟩
  exact h.next.next.data.trans (by cases b <;> cases c <;> decide)

theorem State.change (h : State x k v) (w : Nat) :
    State (Three.write x w) w v := by
  refine ⟨h.clock.edit _,?_⟩
  rw [←h.data,pins,pins,Three.elsewhere _ _ _ (by unfold Three.slot;omega),
    Three.elsewhere _ _ _ (by unfold Three.slot;omega)]

theorem State.redirect (h : State x k v) (j w i : Nat) :
    let y := frame x (98304*j)
    State (frame (Three.write y w) (98304*i)) (w+i)
      (runData w (runData k v j) i) :=
  ((h.cycles j).change w).cycles i

end PairRegister

end Rule30.Grid.Revisit.Visit
