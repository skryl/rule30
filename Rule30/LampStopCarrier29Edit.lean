import Rule30.LampStopCarrier29EditRun

/-! An intervention at one generated zero postpones the next activation by exactly one cycle. The same suffix is available after it. -/
namespace Rule30.LampStop.Carrier29.Edit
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
variable {x : Row} {n p k : Nat} {w : List Bool}

def raised (x : Row) (n : Nat) := Quad.Pulse.Beat.Toggle.Meet.force (frame x 156) (n+230) true

theorem raised_band (d : Band (frame x 156) (n+230) (edge false 156)) :
    Band (raised x n) (n+230) changed := by
  intro i l
  rw [raised,Quad.Pulse.Beat.Toggle.Meet.force,changed,Nat.testBit_xor]
  by_cases h : i=0
  · subst i
    rw [if_pos (by omega),(result false).1]
    rfl
  have a : (1:Nat).testBit i=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  rw [if_neg (by omega),d _ l,a,Bool.xor_false]

theorem unchanged (a : Shows x (n+230) (source false)) :
    Shows (raised x n) (n+230) ((source false).drop 156) := by
  have e (r : Int) (h : -↑(n+230:Nat)+1≤r) : raised x n r=frame x 156 r := by
    rw [raised,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  intro t l
  rw [List.length_drop] at l
  have u := a (156+t) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at u
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]
  exact u

theorem late_signal (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n false 0) :
    Shows (raised x n) (n+715) late := by
  have z := generated hn a s
  have t := raised_band (stages z s (Nat.le_refl 156))
  let r := 1400
  have f := Lane.view (raised x n) r
  have d := (f.history (w:=n+230) (u:=(source false).drop 156) (by omega)
    (by unfold r;decide +kernel)).mpr (unchanged z)
  have o := Field.Pair.Prime.parts_ok (n:=r+(n+230)) (by omega) ⟨d⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+(n+230)+j:Nat):Int)= -↑(n+230+j:Nat) by omega,t j hj]) more
  rw [show r+(n+230)+485=r+(n+715) by omega] at o
  exact (f.history (by omega) (by unfold r;decide +kernel)).mp o.future

theorem timed (h : Shows x n late) :
    (∀r<361,trit x n r=clock (5+156+r)) ∧ Shows (frame x 361) n pulse := by
  unfold late at h
  constructor
  · intro r l
    have z := h r (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    exact z
  intro t l
  have z := h (361+t) (by simp;omega)
  rw [List.getElem_append_right (by simp),
    Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  exact z

theorem untouched {y : Row} {w : List Bool}
    (h : Packed y k p w) (l : n+230<k) : Packed (Quad.Pulse.Beat.Toggle.Meet.force y (n+230) true) k p w := by
  induction w generalizing p k with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨s,d⟩ := h
    refine ⟨?_,ih d (by omega)⟩
    intro i g
    rw [Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega),s _ g]

theorem extra (hn : 2≤n) (a : Shows x n pulse) (p : Packed x n 0 (false::w)) :
    Shows (frame (raised x n) 361) (n+715) pulse ∧
    Packed (frame (raised x n) 361) (n+715) 0 w := by
  obtain ⟨s,d⟩ := p
  have h := transmit hn a s
  have u := quiet (t:=156) d (fun r l => visible h (by simp [charge];omega))
  obtain ⟨f,g⟩ := timed (late_signal hn a s)
  exact ⟨g,period (quiet (untouched u (n:=n) (by omega)) f) (by decide)⟩

theorem saturated (b : Bool) (hn : 2≤n) (a : Shows x n pulse)
    (p : Packed x n 0 (b::w)) :
    Shows (frame (raised x n) 361) (n+715) pulse ∧
    Packed (frame (raised x n) 361) (n+715) 0 w := by
  cases b
  · exact extra hn a p
  have g : frame x 156 (-↑(n+230:Nat))=true := (pin hn a (show Slot x n true 0 from p.1)).2
  have eq : raised x n=frame x 156 := by
    funext j
    unfold raised Quad.Pulse.Beat.Toggle.Meet.force
    split
    · subst j; exact g.symm
    rfl
  rw [eq,←Ruler.add,show 156+361=charge true by decide]
  exact next hn a p

end Rule30.LampStop.Carrier29.Edit
