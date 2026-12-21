import Rule30.LampStopCarrier29PairPin

/-! An edit at one generated site launches the opposite state with identical latency. -/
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

namespace Pin
variable {x : Row} {n t p : Nat} {b : Bool} {q : Carry}

def Band (x : Row) (n r : Nat) :=
  ∀i : Nat,i<185 → x (-↑(n+i:Nat))=r.testBit i

theorem start_band (d : Slot x n 0 (.load b)) :
    Band x (n+143) ((Op.load b).start / 2^143) := by
  intro i l
  rw [Nat.testBit_div_two_pow,show n+143+i=n+(i+143) by omega,d _ (by change i+143<328;omega)]
  rfl

theorem Band.next (s : Band x n p) (h : trit x n 0=q) :
    Band (frame x 1) n (rawTick q p) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,rawTick,Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : i<715),Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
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
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,s 0 (by decide)]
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


theorem generated (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n 0 (.load b)) :
    Shows x (n+143) (middle b) := by
  let r := 12+2*(middle b).length
  have f := Lane.view x r
  have i := (f.history hn (u:=pulse) (by unfold r;rw [show pulse.length=4 by rfl];omega)).mpr a
  have z := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,
      s j (by change j<328;omega)]
    rfl) (pre b)
  rw [Nat.add_assoc] at z
  exact (f.history (by omega) (by unfold r;omega)).mp z.future

theorem stages (a : Shows x (n+143) (middle b)) (s : Slot x n 0 (.load b)) (l : t≤94) :
    Band (frame x t) (n+143) (edge b t) := by
  induction t with
  | zero => rw [Ruler.origin];exact start_band s
  | succ t ih =>
    rw [Ruler.add,edge]
    apply (ih (by omega)).next
    have e : t<(middle b).length := Nat.lt_of_lt_of_le l (small b)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e


def flip (x : Row) (n : Nat) (b : Bool) :=
  Quad.Pulse.Beat.Toggle.Meet.force (frame x 94) (n+143) (!b)

theorem literal (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n 0 (.load b)) :
    x (-↑(n+143:Nat))=(!b) ∧ frame x 94 (-↑(n+143:Nat))=b := by
  have m := generated hn a s
  obtain ⟨one,u⟩ := bit b
  exact ⟨(s 143 (by change 143<328;decide)).trans u,
    (stages m s (Nat.le_refl 94) 0 (by decide)).trans one⟩

theorem changed (d : Band (frame x 94) (n+143) (edge b 94)) :
    Band (flip x n b) (n+143) (result b) := by
  intro i l
  rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,result,Nat.testBit_xor]
  by_cases h : i=0
  · subst i
    rw [if_pos (by omega),(bit b).1]
    cases b <;> rfl
  have e : (1:Nat).testBit i=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  rw [if_neg (by omega),d _ l,e,Bool.xor_false]

theorem retained (a : Shows x (n+143) (middle b)) :
    Shows (flip x n b) (n+143) ((middle b).drop 94) := by
  have e (r : Int) (h : -↑(n+143:Nat)+1≤r) : flip x n b r=frame x 94 r := by
    rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  intro t l
  rw [List.length_drop] at l
  have u := a (94+t) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at u
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]
  exact u

theorem routed (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n 0 (.load b)) :
    Shows (flip x n b) (n+328) (away b) := by
  have z := generated hn a s
  have t := changed (stages z s (Nat.le_refl 94))
  let r := 800
  have f := Lane.view (flip x n b) r
  have d := (f.history (w:=n+143) (u:=(middle b).drop 94) (by omega)
    (by unfold r;cases b <;> decide +kernel)).mpr (retained z)
  have o := Field.Pair.Prime.parts_ok (n:=r+(n+143)) (by omega) ⟨d⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+(n+143)+j:Nat):Int)= -↑(n+143+j:Nat) by omega,t j hj]) (post b)
  rw [show r+(n+143)+185=r+(n+328) by omega] at o
  exact (f.history (by omega) (by unfold r;cases b <;> decide +kernel)).mp o.future

theorem opposite (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n 0 (.load b)) :
    Signal (flip x n b) (n+328) 96 136 (some (!b)) := by
  have h := routed hn a s
  unfold away at h
  refine ⟨by decide,?_,?_⟩
  · intro r l
    have z := h r (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    exact z
  intro t l
  have z := h (136+t) (by change t<(flag (!b)).length at l;simp;omega)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  exact z

end Pin

end Rule30.LampStop.Carrier29.Pair
