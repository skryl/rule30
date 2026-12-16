import Rule30.CopperGuardBatchAge

/-!
Calibrating all positive slots with one strobe multiplier. Each
new bit changes the phase at one slot, preserving all previously
calibrated slots. No search for a halt time occurs here.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open Queue.Fast (Clock)

theorem oddGap (s n j : Nat) (h : j<s) :
    ∃ z, gap s n j=2^order j*(1+2*z) := by
  obtain ⟨x,a⟩ := prefixShape s n j
  obtain ⟨y,b⟩ := prefixShape s n s
  let d := order s-(order j+1)
  let u := 2^d*(1+2*y)
  have e : origin s n s=3+2^order j*(2*u) := by
    rw [b,show order s=order j+1+d by unfold d order;omega,Nat.pow_add _ _ d,
      Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  have m := originLe s n j (Nat.le_of_lt h)
  rw [a,e] at m
  have p := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left m) (Nat.two_pow_pos _)
  refine ⟨x-u,?_⟩
  rw [gap,a,e,Nat.add_sub_add_left,←Nat.mul_sub]
  congr 1
  omega

def read (c : Clock) (k t : Nat) := c.row (t+2^k) (c.tap (k+1))
def bias (c : Clock) (k : Nat) := if read c k 0 then 0 else 2^(k+1)
def bump (k j : Nat) := 2^(k+1-order j)
def phase (c : Clock) (s n j p : Nat) :=
  read c (rank s n) (bias c (rank s n)+p*gap s n j)

variable (c : Clock) (s n : Nat)

theorem base : phase c s n s 1=true := by
  have a : gap s n s=0 := Nat.sub_self _
  rw [phase,a,Nat.mul_zero,Nat.add_zero,bias]
  split
  · assumption
  rename_i h
  rw [read,Nat.add_comm,Bool.eq_not_of_ne (c.front _ _).1]
  simp [read] at h
  rw [h];rfl

theorem adjust (j i p z : Nat) (a : j≤s) (e : gap s n i=2^order j*z) :
    phase c s n i (p+bump (rank s n) j)=
      (phase c s n i p ^^ decide (z%2=1)) := by
  have h : order j≤rank s n+1 := by unfold order rank count;omega
  have f : bump (rank s n) j * gap s n i=2^(rank s n+1)*z := by
    rw [bump,e,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel h]
  rw [phase,phase,Nat.add_mul,f,←Nat.add_assoc,read,Nat.add_right_comm,c.stride]
  rfl

theorem flip (j p : Nat) (a : j<s) :
    phase c s n j (p+bump (rank s n) j)=(!phase c s n j p) := by
  obtain ⟨z,e⟩ := oddGap s n j a
  rw [adjust _ _ _ _ _ _ _ (Nat.le_of_lt a) e,show (1+2*z)%2=1 by omega]
  simp

theorem hold (j i p : Nat) (a : j<i) (h : i≤s) :
    phase c s n i (p+bump (rank s n) j)=phase c s n i p := by
  rcases Nat.eq_or_lt_of_le h with rfl|f
  · simp [phase,gap]
  obtain ⟨z,e⟩ := oddGap s n i f
  let d := order i-(order j+1)
  have u : gap s n i=2^order j*(2*(2^d*(1+2*z))) := by
    rw [e,show order i=order j+1+d by unfold d order;omega,Nat.pow_add _ _ d,
      Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  rw [adjust _ _ _ _ _ _ _ (by omega) u]
  simp

def tune : Nat → Nat
  | 0 => 1
  | t+1 =>
    let p := tune t
    let j := s-(t+1)
    if phase c s n j p then p else p+bump (rank s n) j

theorem tuned (t : Nat) (h : t≤s) :
    tune c s n t%4=1 ∧ ∀ j, s-t≤j → j≤s → phase c s n j (tune c s n t)=true := by
  induction t with
  | zero =>
    refine ⟨rfl,fun j a b => ?_⟩
    have : j=s := by omega
    subst j
    exact base c s n
  | succ t ih =>
    obtain ⟨o,m⟩ := ih (by omega)
    let i := s-(t+1)
    have a : i<s := by unfold i;omega
    have e : tune c s n (t+1) =
        if phase c s n i (tune c s n t) then tune c s n t
        else tune c s n t+bump (rank s n) i := rfl
    rw [e]
    split
    · rename_i q
      refine ⟨o,fun j l u => ?_⟩
      by_cases g : j=i
      · rw [g];exact q
      exact m _ (by unfold i at *;omega) u
    rename_i q
    constructor
    · have g : 2≤rank s n+1-order i := by unfold rank count order;omega
      rw [bump,show rank s n+1-order i=2+(rank s n+1-order i-2) by omega,
        Nat.pow_add _ 2,show 2^2=4 by decide]
      omega
    intro j l u
    by_cases g : j=i
    · rw [g,flip _ _ _ _ _ a,Bool.eq_false_iff.mpr q];rfl
    rw [hold _ _ _ _ _ _ (by unfold i at *;omega) u]
    exact m _ (by unfold i at *;omega) u

end Rule30.Copper.GuardBatch
