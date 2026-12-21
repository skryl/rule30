import Rule30.LampStopCarrier29PairEnter
import Rule30.LampStopCarrier29PairUse
import Rule30.LampStopCarrier29PairLeave
import Rule30.LampStopCarrier29PairIdle

/-! Open arrival transport for the two markers, with the incoming count still present in the first departure date. -/
namespace Rule30.LampStop.Carrier29.Pair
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

variable {x : Row} {n p t r : Nat} {o : Op} {b : Bool}

theorem witness (o : Op) (b : Bool) :
    ∃cs, Field.Pair.Prime.parts (mark (o.input b)) (report o b) cs o.span o.start=true := by
  cases o with
  | load d =>
    cases d
    · exact ⟨_,enterLow_ok⟩
    exact ⟨_,enterHigh_ok⟩
  | use =>
    cases b
    · exact ⟨_,useLow_ok⟩
    exact ⟨_,useHigh_ok⟩
  | release =>
    cases b
    · exact ⟨_,leaveLow_ok⟩
    exact ⟨_,leaveHigh_ok⟩

theorem transmit (l : 2≤n) (a : Shows x n (mark (o.input b))) (s : Slot x n 0 o) :
    Shows x (n+o.span) (report o b) := by
  let r := 2*(report o b).length+2*(mark (o.input b)).length
  have f := Lane.view x r
  have i := (f.history l (u:=mark (o.input b)) (by unfold r;omega)).mpr a
  obtain ⟨cs,c⟩ := witness o b
  have u := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s _ hj]
    rfl) c
  rw [Nat.add_assoc] at u
  exact (f.history (by omega) (by unfold r;omega)).mp u.future

theorem pass (h : Shows x n (report o b)) :
    (∀r<o.age b,trit x n r=clock (o.shift+r)) ∧ Shows (frame x (o.age b)) n (mark (o.output b)) := by
  unfold report wait at h
  constructor
  · intro r l
    have z := h r (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    exact z
  intro t l
  have z := h (o.age b+t) (by simp;omega)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  exact z

theorem aligned (o : Op) (b : Bool) : (o.shift+o.age b)%29=0 := by
  cases o with
  | load a => cases a <;> cases b <;> rfl
  | _ => cases b <;> rfl

theorem go (h : Signal x n p t (o.input b)) (l : 2≤n) (s : Slot x n p o) :
    Signal x (n+o.span) (p+o.shift) (t+o.age b) (o.output b) := by
  have u := (period (quiet (v:=[o]) ⟨s,trivial⟩ h.prior) (u:=0) h.aligned).1
  obtain ⟨c,d⟩ := pass (transmit l h.active u)
  have := h.aligned
  have z := aligned o b
  refine ⟨by omega,?_,by rw [Ruler.add];exact d⟩
  intro r hr
  by_cases m : r<t
  · have f := (quiet (v:=[o]) ⟨s,trivial⟩ (t:=r) (fun _ g => h.prior _ (by omega))).1.out
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show p+r+o.shift=p+o.shift+r by omega] at f
    exact f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt m)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (c j (by omega)).trans (clock_congr (by omega))

theorem load (h : Arrival x n p t) (l : 2≤n) (s : Slot x n p (.load b)) :
    Signal x (n+328) (p+2) (t+230) (some b) :=
  by cases b <;> exact go (o:=.load _) (b:=false) ⟨h.aligned,h.prior,h.active⟩ l s

theorem useBit (h : Signal x n p t (some b)) (l : 2≤n) (s : Slot x n p .use) :
    Signal x (n+481) (p+4) (t+(344+29*b.toNat)) (some b) :=
  go (b:=b) h l s

theorem release (h : Signal x n p t (some b)) (l : 2≤n) (s : Slot x n p .release) :
    Arrival x (n+199) (p+1) (t+144) := by
  have v := go (b:=b) h l s
  exact ⟨v.aligned,v.prior,v.active⟩

theorem Signal.contact (h : Signal x n p t (some b)) :
    frame x t (1-↑n)=(!b) ∧ trit x n t≠clock (p+t) := by
  have e := h.active 0 (by cases b <;> decide +kernel)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at e
  rw [clock_congr (u:=0) h.aligned,Quad.Pulse.Beat.Toggle.trit,e]
  cases b
  · exact ⟨(show ∀u v : Bool,triple u v=hot → v=true by decide) _ _ e,by change hot≠cold;decide⟩
  exact ⟨(show ∀u v : Bool,triple u v=warm → v=false by decide) _ _ e,by change warm≠cold;decide⟩

end Rule30.LampStop.Carrier29.Pair
