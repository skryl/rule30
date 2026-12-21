import Rule30.LampStopCarrier29Pair

/-! Every unread instruction remains in place with the same periodic offset. -/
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


variable {x : Row} {n p t : Nat} {o : Op} {v : List Op}

theorem Op.tick_word (o : Op) (t : Nat) :
    o.word (t+1)=o.tick (clock t) (o.word t) := by
  unfold Op.word
  rw [←clock_mod t,←Op.phase]
  by_cases l : t%29=28
  · rw [l,show (t+1)%29=0 by omega,show Nat.succ 28=29 by rfl,cycle,Op.phase]
  rw [show (t+1)%29=t%29+1 by omega]

theorem Op.output_word (o : Op) (p : Nat) :
    Growth.triple ((o.word p).testBit (o.span-2)) ((o.word p).testBit (o.span-1))=
      clock (p+o.shift) :=
  (tip o ⟨p%29,by omega⟩).trans (clock_congr (by dsimp;omega))

theorem Slot.out (s : Slot x n p o) :
    trit x (n+o.span) 0=clock (p+o.shift) := by
  have : 2≤o.span := by cases o <;> simp [Op.span]
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show (2-↑(n+o.span:Nat):Int) = -↑(n+(o.span-2):Nat) by omega,
    show (1-↑(n+o.span:Nat):Int) = -↑(n+(o.span-1):Nat) by omega,
    s _ (by omega),s _ (by omega),Op.output_word]

theorem Slot.next (s : Slot x n p o) (h : trit x n 0=clock p) :
    Slot (frame x 1) n (p+1) o := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,Op.tick_word,Op.tick,Nat.testBit_mod_two_pow,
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

theorem step (a : Stack x n p v) (h : trit x n 0=clock p) :
    Stack (frame x 1) n (p+1) v := by
  induction v generalizing n p with
  | nil => trivial
  | cons o v ih =>
    rcases a with ⟨f,g⟩
    rw [Stack,show p+1+o.shift=p+o.shift+1 by omega]
    exact ⟨f.next h,ih g f.out⟩

theorem quiet (a : Stack x n p v) (h : ∀r<t,trit x n r=clock (p+r)) :
    Stack (frame x t) n (p+t) v := by
  induction t with
  | zero => simpa [Ruler.origin]
  | succ t ih =>
    rw [← Nat.add_assoc,Ruler.add]
    apply step (ih (fun r l => h _ (by omega)))
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,←show trit x n t=triple (frame x t (2-↑n))
      (frame x t (1-↑n)) by rfl,h _ (by omega)]

theorem period (a : Stack x n p v) {u : Nat} (h : p%29=u%29) :
    Stack x n u v := by
  induction v generalizing p n u with
  | nil => trivial
  | cons o v ih =>
    obtain ⟨s,f⟩ := a
    exact ⟨by intro i l; rw [s _ l,Op.word,Op.word,h], ih f (by omega)⟩


end Rule30.LampStop.Carrier29.Pair
