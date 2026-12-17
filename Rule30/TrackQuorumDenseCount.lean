import Rule30.TrackQuorumDenseGuard
import Rule30.TrackQuorumBankRecover

/-! At the calibrated dates of Bank.Cost.recover the memory partition
is exact. All stationary histories up to that date carry precisely the
first n input symbols, with early endings distinguished. -/
namespace Rule30.TrackQuorum.Dense
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Bank.Cost (Meter memory board Exact memoryEq recover)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {p : CTS.Program} {m : Meter α} {z : Word} {lag : Nat}

theorem classes (h : Exact m (board p z) lag) (w v : Word) (n : Nat) :
    memory m (board p w) (Bank.Cost.date p n)=memory m (board p v) (Bank.Cost.date p n) ↔
    w.take n=v.take n := by
  refine ⟨recover h,fun e => ?_⟩
  have a := (exact p w v n).mpr e
  have b := signed p (3*n)
  apply memoryEq (y:=board p w) (z:=board p v) (s:=0) rfl (Nat.zero_le _)
  intro i _ l
  apply a
  unfold Bank.Cost.date at l
  unfold tap at b
  omega

def count (n : Nat) := 2^(n+1)-1

def encode : Word → Nat
  | [] => 0
  | b::u => 2*encode u+b.toNat+1

def decode : Nat → Nat → Word
  | 0,_ => []
  | _+1,0 => []
  | n+1,i+1 => decide (i%2=1) :: decode n (i/2)

theorem plus (n : Nat) : count (n+1)=2*count n+1 := by
  have a := Nat.two_pow_pos (n+1)
  rw [count,count,Nat.pow_succ _ (n+1)];omega

theorem positive (n : Nat) : 0<count n := by
  cases n with
  | zero => decide
  | succ n => rw [plus];omega

theorem index {w : Word} {n : Nat} (l : w.length≤n) :
    encode w<count n ∧ decode n (encode w)=w := by
  induction w generalizing n with
  | nil =>
    refine ⟨positive n,?_⟩
    cases n <;> rfl
  | cons b w ih =>
    rw [List.length_cons] at l
    match n with
    | 0 => omega
    | n+1 =>
      obtain ⟨a,r⟩ := ih (n:=n) (by omega)
      rw [plus,encode,decode]
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;>
        rw [show (2*encode w+_)/2=encode w by omega,r] <;>
        constructor
      · omega
      · rw [decide_eq_false (by omega)]
      · omega
      · rw [decide_eq_true (by omega)]

theorem within (n : Nat) {i : Nat} (l : i<count n) :
    (decode n i).length≤n ∧ encode (decode n i)=i := by
  induction n generalizing i with
  | zero =>
    have e : count 0=1 := rfl
    rw [show i=0 by omega];exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    match i with
    | 0 => exact ⟨Nat.zero_le _,rfl⟩
    | i+1 =>
      rw [plus] at l
      obtain ⟨a,b⟩ := ih (i:=i/2) (by omega)
      rw [decode,List.length_cons,encode,b]
      refine ⟨by omega,?_⟩
      by_cases g : i%2=1
      · rw [decide_eq_true g,Bool.toNat_true];omega
      rw [decide_eq_false g,Bool.toNat_false];omega

def covers (p : CTS.Program) (m : Meter α) (n : Nat) (pool : List α) :=
  ∀w,memory m (board p w) (Bank.Cost.date p n)∈pool

theorem optimal (h : Exact m (board p z) lag) (n : Nat) :
    (∃pool,covers p m n pool ∧ pool.length=count n) ∧
    (∀pool,covers p m n pool → count n≤pool.length) := by
  classical
  let key := fun i => memory m (board p (decode n i)) (Bank.Cost.date p n)
  constructor
  · refine ⟨(List.range (count n)).map key,fun w => ?_,by rw [List.length_map,List.length_range]⟩
    obtain ⟨a,b⟩ := index (w:=w.take n) (n:=n) (by rw [List.length_take];omega)
    apply List.mem_map.mpr
    refine ⟨_,List.mem_range.mpr a,?_⟩
    unfold key
    rw [b,classes h,List.take_take,Nat.min_self]
  intro pool d
  by_cases e : count n≤pool.length
  · exact e
  obtain ⟨i,j,a,b,c⟩ := DFA.Predict.duplicate key (pool:=pool) (n:=count n-1)
    (by omega) (fun i _ => d _)
  obtain ⟨u,v⟩ := within n (i:=i) (by omega)
  obtain ⟨r,s⟩ := within n (i:=j) (by omega)
  unfold key at c
  rw [classes h,List.take_of_length_le u,List.take_of_length_le r] at c
  rw [c,s] at v
  omega

end Rule30.TrackQuorum.Dense
