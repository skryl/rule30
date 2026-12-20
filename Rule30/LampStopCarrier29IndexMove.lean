import Rule30.LampStopCarrier29IndexIdle
import Rule30.LampStopCarrier29IndexZero
import Rule30.LampStopCarrier29IndexOne

/-! Each independent data bit advances the marker by 1008 rays in 718 ticks. -/
namespace Rule30.LampStop.Carrier29.Index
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

variable {x : Row} {n p t r : Nat} {b : Bool} {u v : List Bool}

theorem transmit (h : 2≤n) (a : Shows x n pulse) (s : FieldAt x n b 0) :
    Shows x (n+1008) signal := by
  let r := 12+2*signal.length
  have f := Lane.view x r
  have i := (f.history h (u:=pulse) (by unfold r;rw [show pulse.length=4 by rfl];omega)).mpr a
  have w : ∃cs,Field.Pair.Prime.parts pulse signal cs 1008 (base b)=true := by
    cases b
    · exact ⟨_,checkZero⟩
    exact ⟨_,checkOne⟩
  obtain ⟨cs,c⟩ := w
  have o := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s j (by omega)]
    rfl) c
  rw [Nat.add_assoc] at o
  exact (f.history (by omega) (by unfold r;omega)).mp o.future

theorem watch (h : Shows x n signal) :
    (∀r<718,trit x n r=clock (7+r)) ∧ Shows (frame x 718) n pulse := by
  unfold signal train at h
  constructor
  · intro r l
    have z := h r (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    exact z
  intro t l
  have z := h (718+t) (by simp;omega)
  rw [List.getElem_append_right (by simp),
    Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  exact z

theorem hold (h : Arrival x n p t) (s : FieldAt x n b p) (l : r≤t) :
    FieldAt (frame x r) n b (p+r) :=
  (quiet (w:=[b]) ⟨s,trivial⟩ (t:=r) (fun _ e => h.prior _ (by omega))).1

theorem active (h : Arrival x n p t) (s : FieldAt x n b p) : FieldAt (frame x t) n b 0 := by
  have q : Fields (frame x t) n 0 [b] :=
    period (w:=[b]) (p:=p+t) ⟨hold h s (Nat.le_refl _),trivial⟩ h.aligned
  exact q.1

theorem go (h : Arrival x n p t) (hn : 2≤n) (s : FieldAt x n b p) :
    Arrival x (n+1008) (p+7) (t+718) := by
  obtain ⟨c,d⟩ := watch (transmit hn h.active (active h s))
  have a := h.aligned
  refine ⟨by omega,?_,by rw [Ruler.add];exact d⟩
  intro r hr
  by_cases q : r<t
  · have g := (hold h s (Nat.le_of_lt q)).out
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show p+r+7=p+7+r by omega] at g
    exact g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (c k (by omega)).trans (clock_congr (by omega))

theorem through (u : List Bool) (h : Arrival x n p t) (hn : 2≤n) (g : Fields x n p (u++v)) :
    Arrival x (n+1008*u.length) (p+7*u.length) (t+718*u.length) ∧
    Fields x (n+1008*u.length) (p+7*u.length) v := by
  induction u generalizing n p t with
  | nil => simpa using And.intro h g
  | cons b u ih =>
    rw [List.cons_append] at g
    obtain ⟨f,d⟩ := g
    rw [List.length_cons,show t+718*(u.length+1)=t+718+718*u.length by omega,
      show n+1008*(u.length+1)=n+1008+1008*u.length by omega,
      show p+7*(u.length+1)=p+7+7*u.length by omega]
    exact ih (go h hn f) (by omega) d

end Rule30.LampStop.Carrier29.Index
