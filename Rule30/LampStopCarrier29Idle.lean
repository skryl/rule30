import Rule30.LampStopCarrier29

/-! The whole unread stack follows the clock literally until first contact. -/
namespace Rule30.LampStop.Carrier29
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

variable {x : Row} {b : Bool} {p n t : Nat} {w : List Bool}

theorem Slot.out (s : Slot x n b p) :
    trit x (n+715) 0=clock (p+5) := by
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show (2-↑(n+715:Nat):Int) = -↑(n+713:Nat) by omega,
    show (1-↑(n+715:Nat):Int) = -↑(n+714:Nat) by omega,
    s 713 (by decide),s 714 (by decide),output_word]

theorem Slot.next (s : Slot x n b p) (h : trit x n 0=clock p) :
    Slot (frame x 1) n b (p+1) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,tick_word,rawTick,Nat.testBit_mod_two_pow,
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

theorem step (a : Packed x n p w) (h : trit x n 0=clock p) :
    Packed (frame x 1) n (p+1) w := by
  induction w generalizing n p with
  | nil => trivial
  | cons b w ih =>
    rcases a with ⟨f,g⟩
    rw [Packed,show p+1+5=p+5+1 by omega]
    exact ⟨f.next h,ih g f.out⟩

theorem quiet (a : Packed x n p w) (h : ∀r<t,trit x n r=clock (p+r)) :
    Packed (frame x t) n (p+t) w := by
  induction t with
  | zero => simpa [Ruler.origin]
  | succ t ih =>
    rw [← Nat.add_assoc,Ruler.add]
    apply step (ih (fun r l => h _ (by omega)))
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,←show trit x n t=triple (frame x t (2-↑n))
      (frame x t (1-↑n)) by rfl,h _ (by omega)]

theorem period (a : Packed x n p w) {u : Nat} (h : p%29=u%29) :
    Packed x n u w := by
  induction w generalizing p n u with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨s,f⟩ := a
    exact ⟨by intro i l; rw [s _ l,word,word,h], ih f (by omega)⟩

end Rule30.LampStop.Carrier29
