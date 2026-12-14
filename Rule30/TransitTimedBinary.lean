import Rule30.TransitTimedDigits

/-!
For Queue the second sample is a single raw bit at the next tap.
It completes the three-bit terminator test. The first half of the
window excludes all powers above the end, including for an empty word.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed.Binary
open Queue (Panel body rank limit signals someUpTo)
open Pulse (Word)

variable (q : Panel)

theorem bit {n i a d : Nat}
    (e : n+1+d=2^i*(n/2^i+a)) (h : (n/2^i+a)%4=2) :
    readAt q (q.stream (n+1)) i (q.tap (i+2)) d=true ↔ (n/2^i+a)%8=2 := by
  let b := n/2^i+a
  have u : n+1+(d+2^i*2)=2^(i+2)*((b+2)/4) := by
    rw [←Nat.add_assoc,e,←Nat.mul_add,Nat.pow_add, Nat.mul_assoc,
      show 2^2*((b+2)/4)=b+2 by unfold b;omega]
  rw [readAt,q.clock,u,q.active,decide_eq_true_eq]
  unfold b
  omega

def halfWindow (i a d : Nat) := decide (2*d+2^i<2*(2^i*a))

def gate (x : Row) (i a : Nat) :=
  watch q x i a (q.tap (i+2)) (halfWindow i a)

theorem detects (j : Nat) (w : Word) (i a : Nat) (h : a%8=2) :
    gate q (q.deck j w) i a=true ↔ i=limit j w := by
  let n := rank j w
  change gate q (q.stream (n+1)) i a=true ↔ i=limit j w
  rw [gate,test]
  constructor
  · rintro ⟨d,u,r,f,g⟩
    obtain ⟨e,v⟩ := (pulse (plain q n) u).mp f
    have b := (bit q e v).mp g
    have lo := (blank j w i).mp (by change (n/2^i)%8=0;omega)
    have z := Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le (Queue.below j w) (Nat.pow_le_pow_right (by decide) lo))
    change n/2^i=0 at z
    rw [z,Nat.zero_add] at e
    rw [halfWindow,decide_eq_true_eq] at r
    by_cases k : limit j w+1≤i
    · have t := Nat.pow_le_pow_right (show 2>0 by decide) k
      rw [Nat.pow_succ] at t
      have m : n<2^(limit j w) := Queue.below ..
      omega
    omega
  let i := limit j w
  rintro rfl
  obtain ⟨d,u,e⟩ := present n i a (by omega)
  have z : n/2^i=0 := Nat.div_eq_of_lt (Queue.below ..)
  have v : (n/2^i+a)%4=2 := by omega
  refine ⟨d,u,?_,(pulse (plain q n) u).mpr ⟨e,v⟩,(bit q e v).mpr (by omega)⟩
  rw [halfWindow,decide_eq_true_eq]
  rw [z,Nat.zero_add] at e
  have t : 2^i<2*(n+1) := half j w
  unfold i at e t
  omega

def offset (m : Nat) := 2+8*((2*m-4)/8)

theorem timing {v : Word} (h : signals v≠0) :
    let a := offset (signals v)
    2≤a ∧ a%8=2 ∧ a+2≤body v ∧ body v<8*(a-1) := by
  have p := Queue.count h
  have e : 2*signals v=body v := Queue.twice v
  have : body v%8=4 ∨ body v%8=6 := by
    cases v with
    | nil => exact False.elim (h rfl)
    | cons b w => cases b <;> simp [body,Bool.toNat] <;> omega
  dsimp only [offset]
  omega

/-- Only the residue class of the old address is used. In a run
from the installed seed this class is always zero. -/
def write (x : Row) (m phase t : Nat) :=
  if m=0 then decide (t=0) else
    someUpTo t fun i =>
      decide (i%3=phase%3 ∧ t=2^i*(2*m)) && gate q x i (offset m)

theorem matched (j : Nat) (w v : Word) (t : Nat) :
    write q (q.deck j w) (signals v) j t=true ↔ t=2^(limit j w)*body v := by
  rw [write]
  split
  · rename_i h
    rw [(Queue.emptyCount v).mp h,body,Nat.mul_zero,decide_eq_true_eq]
  rename_i h
  obtain ⟨_,r,hb,_⟩ := timing h
  have e : 2*signals v=body v := Queue.twice v
  simp only [Queue.anyBound,Bool.and_eq_true,decide_eq_true_eq,detects q j w _ _ r,e]
  constructor
  · rintro ⟨i,_,⟨_,z⟩,rfl⟩
    exact z
  rintro rfl
  have b : limit j w < 2^limit j w := Nat.lt_two_pow_self
  refine ⟨limit j w,Nat.le_trans (Nat.le_of_lt b) (Nat.le_mul_of_pos_right _ (by omega)),
    ⟨?_,rfl⟩,rfl⟩
  unfold limit;omega

theorem equivalent (j : Nat) (w v : Word) (t : Nat) :
    write q (q.deck j w) (signals v) j t=true ↔ q.Extend (q.deck j w) (signals v) t :=
  (matched ..).trans (q.exactExtension ..).symm

end Rule30.Rotor.Front.Pair.Compass.Timed.Binary
