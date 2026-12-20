import Rule30.LampStopCarrier29EditCheck

/-! The physical bit generated after 156 ticks. Both letters start and idle with a one at this site. -/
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

variable {x : Row} {n t p : Nat} {b : Bool} {q : Carry}

def Band (x : Row) (n r : Nat) :=
  ∀i : Nat,i<485 → x (-↑(n+i:Nat))=r.testBit i

theorem start_band (d : Slot x n b 0) :
    Band x (n+230) (start b / 2^230) := by
  intro i l
  rw [Nat.testBit_div_two_pow,show n+230+i=n+(i+230) by omega,d _ (by omega)]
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


theorem generated (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n b 0) :
    Shows x (n+230) (source b) :=
  panel hn a s (by decide) (read_check b)

theorem stages (a : Shows x (n+230) (source b)) (s : Slot x n b 0) (l : t≤156) :
    Band (frame x t) (n+230) (edge b t) := by
  induction t with
  | zero => rw [Ruler.origin];exact start_band s
  | succ t ih =>
    rw [Ruler.add,edge]
    apply (ih (by omega)).next
    have e : t<(source b).length := Nat.lt_of_lt_of_le l (size b)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e

theorem pin (hn : 2≤n) (a : Shows x n pulse) (s : Slot x n b 0) :
    x (-↑(n+230:Nat))=true ∧ frame x 156 (-↑(n+230:Nat))=b := by
  have m := generated hn a s
  obtain ⟨one,u,_⟩ := result b
  exact ⟨(s 230 (by decide)).trans u,(stages m s (Nat.le_refl 156) 0 (by decide)).trans one⟩

theorem dormant (h : ∀r<156,trit x n r=clock r) (s : Slot x n b 0) :
    frame x 156 (-↑(n+230:Nat))=true := by
  have z := quiet (w:=[b]) ⟨s,trivial⟩ (fun r l => by rw [Nat.zero_add,h r l])
  obtain ⟨u,_⟩ := z
  exact (u 230 (by decide)).trans (result b).2.2

end Rule30.LampStop.Carrier29.Edit
