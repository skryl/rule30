import Rule30.LampStopCarrier29PairTwistLow
import Rule30.LampStopCarrier29PairTwistHigh

/-! The physical low bit toggles after exactly 573 ticks for all lags. -/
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


namespace Twist
variable {x : Row} {n p t : Nat} {b : Bool}

theorem tick_word (t : Nat) :
    word (t+1)=tick (clock t) (word t) := by
  unfold word
  rw [←clock_mod t,←phase]
  by_cases l : t%29=28
  · rw [l,show (t+1)%29=0 by omega,show Nat.succ 28=29 by rfl,cycle,phase]
  rw [show (t+1)%29=t%29+1 by omega]

theorem output_word (p : Nat) :
    Growth.triple ((word p).testBit (763-2)) ((word p).testBit (763-1))=
      clock (p+7) :=
  (tip ⟨p%29,by omega⟩).trans (clock_congr (by dsimp;omega))

theorem Slot.out (s : Slot x n p) :
    trit x (n+763) 0=clock (p+7) := by
  have : 2≤763 := by decide
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show (2-↑(n+763:Nat):Int) = -↑(n+(763-2):Nat) by omega,
    show (1-↑(n+763:Nat):Int) = -↑(n+(763-1):Nat) by omega,
    s _ (by omega),s _ (by omega),output_word]

theorem Slot.next (s : Slot x n p) (h : trit x n 0=clock p) :
    Slot (frame x 1) n (p+1) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,tick_word,tick,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,s _ hi,←h]
  congr 1
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1= (-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,s 0 (by omega)]
      cases x (1-↑n) <;> cases x (2-↑n) <;>
        simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
    | succ i =>
      have z (k : Nat) (l : k≤3) : k.testBit (i+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show -↑(n+(i+2):Nat)+1= (-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2= (-↑(n+i:Nat):Int) by omega,
        s (i+1) (by omega),s i (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp


theorem Slot.quiet (a : Slot x n p) (h : ∀r<t,trit x n r=clock (p+r)) :
    Slot (frame x t) n (p+t) := by
  induction t with
  | zero => simpa [Ruler.origin]
  | succ t ih =>
    rw [← Nat.add_assoc,Ruler.add]
    apply (ih (fun r l => h _ (by omega))).next
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,←show trit x n t=triple (frame x t (2-↑n))
      (frame x t (1-↑n)) by rfl,h _ (by omega)]

theorem transmit (l : 2≤n) (a : Shows x n (flag b)) (s : Slot x n 0) :
    Shows x (n+763) (report b) := by
  let r := 2*(report b).length+2*(flag b).length
  have f := Lane.view x r
  have i := (f.history l (u:=flag b) (by unfold r;omega)).mpr a
  obtain ⟨cs,c⟩ : ∃cs,Field.Pair.Prime.parts (flag b) (report b) cs 763 start=true := by
    cases b
    · exact ⟨_,checkedLow⟩
    exact ⟨_,checkedHigh⟩
  have u := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s _ hj]
    rfl) c
  rw [Nat.add_assoc] at u
  exact (f.history (by omega) (by unfold r;omega)).mp u.future


theorem pass (h : Shows x n (report b)) :
    (∀r<573,trit x n r=clock (7+r)) ∧ Shows (frame x 573) n (flag (!b)) := by
  unfold report at h
  constructor
  · intro r l
    have z := h r (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    exact z
  intro t l
  have z := h (573+t) (by simp;omega)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  exact z

theorem turn (h : Signal x n p t (some b)) (l : 2≤n) (s : Slot x n p) :
    Signal x (n+763) (p+7) (t+573) (some (!b)) := by
  have u : Slot (frame x t) n 0 := by
    intro i g
    rw [(s.quiet h.prior) i g,word,word,h.aligned]
  obtain ⟨c,d⟩ := pass (transmit (b:=b) l h.active u)
  have := h.aligned
  refine ⟨by omega,?_,by rw [Ruler.add];exact d⟩
  intro r hr
  by_cases m : r<t
  · have f := (s.quiet (t:=r) (fun _ g => h.prior _ (by omega))).out
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show p+r+7=p+7+r by omega] at f
    exact f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt m)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (c j (by omega)).trans (clock_congr (by omega))

end Twist

end Rule30.LampStop.Carrier29.Pair
