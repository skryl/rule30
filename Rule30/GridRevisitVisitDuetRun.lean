import Rule30.GridRevisitVisitDuetRoutes
import Rule30.GridRevisitVisitDuetEffects

/-!
First the eastern count is added to the western one. Exactly 468
ticks later the complete western field depends only on the first
choice. The next 42 ticks apply the second write on that same field.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {s : Tape} {u : Program}
open Logic (Six chunk)

def start (i : Nat) := 12*i
def middle (i : Nat) := 12*i+468
def finish (i : Nat) := 12*i+510

def see (x : Tape) (n t : Nat) := drop (steps x t) (n+696)

theorem views (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate u) s) :
    let w := fillTrace (stack i) s
    let y := opening (which u) w
    see x n (start i)=w ∧ see x n (middle i)=y ∧
      see x n (finish i)=closing u y := by
  have t : drop (steps x (12*i)) n=
      prefixTape (plate u) (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  have e := endStock (w:=plate u) t
  obtain ⟨g,p⟩ := packet (route u) hn h.mark t
  rw [(constants u).1] at g p e
  have v := p.future
  rw [payload,←List.reverse_reverse (lead (which u))] at v
  have z := Live.split v
  rw [At] at z
  simp only [List.length_reverse] at z
  have m : see x n (middle i)=opening (which u) (fillTrace (stack i) s) := by
    rw [see,middle,steps_add,←length (which u),steps_add,Repeat.before,
      show trace _ _ _=(lead (which u)).reverse from z.1,
      Repeat.before,show trace _ _ _=stack (count (which u)) from g,e]
    rfl
  refine ⟨e,m,?_⟩
  have last : Future (steps x (middle i)) (n+696) (later u) := by
    rw [middle,steps_add,←length (which u),steps_add]
    exact z.2
  have ll := last
  rw [Future,(constants u).2] at ll
  rw [show finish i=middle i+42 from rfl,see,steps_add,Repeat.before,ll]
  rw [see] at m
  rw [m]
  rfl

theorem program {v : Selector} (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape (plate (choose b v)) s)
    (p : Stores s (phase 0 a) true) :
    Effect (see x n (start i)) (see x n (middle i)) (a+i) (first b) ∧
    Effect (see x n (middle i)) (see x n (finish i)) (a+i) (second v) := by
  obtain ⟨f,m,l⟩ := views hn h d
  rw [f,m,l,(choices b v).1]
  exact pair (transfer p i) b v

end Rule30.Grid.Revisit.Visit.Duet
