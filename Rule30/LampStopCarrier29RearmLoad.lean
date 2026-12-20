import Rule30.LampStopCarrier29Rearm

/-! Unwinding only the common quiet carrier. The western payload is independent of the counter. -/
namespace Rule30.LampStop.Carrier29.Rearm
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

open Three (western)

def West (x : Row) (n : Nat) : Tape := drop (western x) n
def preload (a : Trace) (s : Tape) := Repeat.unscan a.reverse s
def prep (w m : Nat) (a : Trace) (s : Tape) := Rec.concat w.testBit m (preload a s)
def signal (h : Nat) := carrier 0 (29*h) ++ pulse

variable {x : Row} {n p t k w m : Nat} {i u v : Trace} {s : Tape}

theorem ready (a : Arrival x n p (t+29*k)) : Arrival (frame x t) n 0 (29*k) := by
  have := a.aligned
  refine ⟨by omega,?_,by rw [←Ruler.add];exact a.active⟩
  intro r l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (a.prior _ (by omega)).trans (clock_congr (by omega))

theorem inspect (a : Arrival x n 0 (29*k)) : Shows x n (incoming (decide (0<k))) := by
  by_cases h : 0<k
  · intro r l
    simp [incoming,h,carrier] at l ⊢
    simpa only [Nat.zero_add] using a.prior r (by omega)
  have z : k=0 := by omega
  subst k
  simpa only [show 29*0=0 by rfl,Ruler.origin] using a.active

theorem finish (h : Shows x n (signal k)) : Arrival x n 0 (29*k) := by
  unfold signal carrier at h
  refine ⟨by omega,?_,?_⟩
  · intro r l
    have z := h r (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    exact z
  intro t l
  have z := h (29*k+t) (by simp;omega)
  rw [List.getElem_append_right (by simp),
    Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  exact z

theorem move (l : 2≤n) (h : Shows x n u) :
    West (frame x u.length) n=fillTrace u.reverse (West x n) := by
  let r := 2*u.length+2
  have v := Lane.view x r
  have d := (v.history (u:=u) l (by unfold r;omega)).mpr h
  rw [Future] at d
  unfold West
  rw [←(v.advance u.length).tail (by unfold r;omega), Repeat.before,d,v.tail (by omega)]

theorem release (l : 2≤n) (h : Shows x n u) (e : West x n=preload u s) :
    West (frame x u.length) n=s := by
  rw [move l h,e,preload,Repeat.packed]

theorem transfer (l : 2≤n) (g : Shows x n (u++v)) (e : West x n=preload u s) :
    Shows (frame x u.length) n v ∧ West (frame x u.length) n=s := by
  constructor
  · intro t d
    have h := g (u.length+t) (by simp;omega)
    rw [List.getElem_append_right (by omega),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at h
    simp only [Nat.add_sub_cancel_left] at h
    exact h
  apply release l _ e
  intro t d
  have h := g t (by simp;omega)
  rw [List.getElem_append_left d] at h
  exact h

theorem farther (e : West x n=prep w m u s) : West x (n+m)=preload u s := by
  rw [show West x (n+m)=drop (West x n) m by
    funext j
    simp [West,drop,Nat.add_assoc],e,prep,Rec.tail]

theorem section_run (l : 2≤n) (a : Shows x n i) (g : West x n=prep w m u s)
    (e : ∃cs, Field.Pair.Prime.parts i (u++v) cs m w=true) :
    Shows (frame x u.length) (n+m) v ∧ West (frame x u.length) (n+m)=s := by
  obtain ⟨cs,c⟩ := e
  let r := 12+2*i.length+2*(u++v).length
  have f := Lane.view x r
  have b := (f.history (u:=i) l (by unfold r;omega)).mpr a
  have o := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨b⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega]
    change West x n j=w.testBit j
    rw [g,prep,Rec.concat,if_pos hj]) c
  rw [Nat.add_assoc] at o
  exact transfer (by omega) ((f.history (by omega) (by unfold r;omega)).mp o.future) (farther g)

end Rule30.LampStop.Carrier29.Rearm
