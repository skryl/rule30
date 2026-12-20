import Rule30.BobbinRelayRailTwentyThreeParallelFieldAlign
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Read both terminal registers on as many successive records as
desired. Within a record scan two cells separated by three ticks,
then advance twelve ticks and repeat. Before the answer both are
high. At the first pair with a low the first cell is the carry.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Finite

def terminal (c : Bool) := digits (if c then "200212200020" else "2002020")

theorem short (c : Bool) : ∃v,register c=terminal c++v := by
  cases c
  · exact ⟨digits "1222",rfl⟩
  · exact ⟨[],rfl⟩

theorem relay (c : Bool) : Works (terminal c) (terminal c) [true] 1 := by
  cases c <;> apply single <;> decide +kernel

variable {x : Tape} {n i : Nat} {c : Bool}

structure State (x : Tape) (n i : Nat) (c : Bool) : Prop where
  count : Distance x n i
  mark : Mark (steps x (12*i)) n (terminal c)
  tail : drop x n=Ripple.tail

theorem output (hn : 2≤n) (h : State x n i c) :
    State (steps x 12) (n+20) i c := by
  have d : drop x n=prefixTape [true] Ripple.tail :=
    h.tail.trans (Ripple.copies _)
  have t := h.count.stock d (prepend _ Ripple.stable)
  obtain ⟨⟨j,_⟩,g⟩ := relay c hn h.mark t Ripple.stable
  have p : Distance x (n+20) (1+i) := by
    rw [Distance,Nat.add_comm 1 i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel]
    rw [show trace (steps (steps x (12*i)) 12) (n+20) 12=stack 1 from g,
      show trace (steps x (12*i)) (n+20) (12*i)=Twin.train history [] i from across h.count t,Nat.add_comm i 1,append_train]
    rfl
  refine ⟨p.split.2,?_,p.split.1.stock (endStock d) Ripple.stable⟩
  rw [←steps_add,Nat.add_comm 12,steps_add]
  exact j

theorem repeatOutput (hn : 2≤n) (h : State x n i c) (k : Nat) :
    State (steps x (12*k)) (n+20*k) i c := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc]
    exact output (by omega) ih

theorem probes (h : State x (n+1) i c) (r : Nat) (l : r≤i) :
    let y := steps x (12*r)
    ((steps y 6 n && steps y 9 n)=true ↔ r<i) ∧
    (r=i → steps y 6 n=c) := by
  dsimp only
  by_cases e : r=i
  · subst r
    cases c
    · have a := extract h.mark 6 (q:=cold) rfl
      simp [a,Carry.bit]
    · have a := extract h.mark 6 (q:=hot) rfl
      have b := extract h.mark 9 (q:=cold) rfl
      simp [a,b,Carry.bit]
  have s : r<i := by omega
  obtain ⟨j,m⟩ := Nat.exists_eq_add_of_le (show r+1≤i by omega)
  have p := h.count
  rw [m] at p
  have f : Mark (steps x (12*r)) (n+1) history.reverse :=
    ⟨p.split.1.split.2.future⟩
  have a := extract f 6 (q:=hot) rfl
  have b := extract f 9 (q:=hot) rfl
  simp [a,b,s,e,Carry.bit]

def sampleBit (x : Row) (p : Script) (k r d : Nat) :=
  sample x (finishTime p+12*k+(12*r+d)) (finishRay p+20*k-1)

theorem echo (p : Script) (c : Bool) (l : valid p ⟨c,0⟩) (k r : Nat)
    (u : r≤(evaluate p ⟨c,0⟩).pulses) :
    let y := evaluate p ⟨c,0⟩
    let g := sampleBit (row (seed p c)) p k r
    ((g 6 && g 9)=true ↔ r<y.pulses) ∧ (r=y.pulses → g 6=y.data) := by
  obtain ⟨h,d⟩ := finish p c l
  have a := repeatOutput (by unfold finishRay;omega)
    ⟨h.pulses,truncate h.mark (short _),d⟩ k
  rw [show finishRay p+20*k=finishRay p+20*k-1+1 by unfold finishRay;omega] at a
  have g := probes a r u
  dsimp only [sampleBit]
  simp only [ordinary,steps_add]
  exact g

end Finite
end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
