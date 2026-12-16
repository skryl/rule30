import Rule30.QuickLibrarySteerPicketVaultLimit

namespace Rule30.Quick.Seven.Library.Steer.Picket.Vault
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The same bound extends to every finite strip of consecutive
stations. The price is a multiplicative factor of 134 per station. -/

open Classical

def up (x : Row) : Row := fun i => x (i+7)
def span (k : Nat) := (7*k+3:Int)
noncomputable def miss (x : Row) (k : Nat) := if Prefix x (span k) then 0 else 1
noncomputable def count (x : Row) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => miss x k + count (run x 4) k n

def coin (x : Row) := (budget x-1)/2
noncomputable def reserve (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => coin x * 134^k + if Prefix x 9 then reserve (up x) k else 0

variable {x : Row} {n : Nat}

theorem commute (x : Row) (n : Nat) :
    run (up x) n = up (run x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih]
    funext i
    simp only [up,Rule30.step]
    rw [show i-1+7=i+7-1 by omega,show i+1+7=i+7+1 by omega]

theorem lift (x : Row) (j : Int) :
    Prefix (up x) j ↔ Prefix x (j+7) := by
  constructor
  · intro h i l
    have a := h (i-7) (by omega)
    rw [up,Int.sub_add_cancel] at a
    exact a.trans (space 0 _ _ (by omega))
  intro h i l
  exact (h (i+7) (by omega)).trans (space 0 _ _ (by omega))

theorem above (h : Prefix x 9) : Head (up x) := (lift x 2).mpr h

theorem advance (h : Prefix x 10) : Prefix (run x 4) 9 := by
  have p : Head (up x) := above (fun i l => h _ (by omega))
  have u := p.next (h 9 (by decide))
  rw [commute] at u
  exact (lift _ 2).mp u

theorem extend (h : Prefix x 9) (q : up x 2=true) : Prefix x 10 := by
  intro i l
  by_cases u : i=9
  · subst i;exact q
  exact h i (by omega)

theorem sooner (h : Prefix x 9) (a : trip x n) : ∃m<n, trip (up x) m := by
  induction n generalizing x with
  | zero =>
    have q := a.2
    exact False.elim (Bool.noConfusion ((show x 2=true from h 2 (by decide)).symm.trans q))
  | succ n ih =>
    cases e : up x 2 with
    | false => exact ⟨0,by omega,fun i l => by omega,e⟩
    | true =>
      obtain ⟨m,l,p⟩ := ih (advance (extend h e)) (rest a)
      rw [←commute] at p
      exact ⟨m+1,by omega,trip.prev e p⟩

theorem price (h : Head x) (a : trip x (n+1)) :
    coin (run x 4) + toll x ≤ coin x := by
  have q : x 2=true := a.1 0 (by omega)
  have e := spend h q
  have d := charge (h.next q) (rest a)
  have u := classify h
  rw [if_pos q] at u
  unfold coin toll
  split
  · omega
  rename_i p
  have r := u.2.2.resolve_left p
  omega

theorem capReserve (k : Nat) (h : Head x) : reserve x k < 134^k := by
  induction k generalizing x with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    have c : coin x<134 := by
      unfold coin
      have a := classify h
      split at a <;> omega
    have d := Nat.mul_le_mul_right (134^k) c
    rw [Nat.succ_mul] at d
    rw [reserve,Nat.pow_succ,Nat.mul_comm _ 134]
    split
    · rename_i p
      have z := ih (above p)
      omega
    have z := Nat.pow_pos (n:=k) (by decide : 0<134)
    omega

theorem debit (k : Nat) (h : Head x) (a : trip x (n+1)) :
    reserve (run x 4) k + miss x k ≤ reserve x k := by
  induction k generalizing x n with
  | zero =>
    have q : x 2=true := a.1 0 (by omega)
    have p : Prefix x (span 0) := by
      intro i l
      change i<3 at l
      by_cases u : i=2
      · subst i;exact q
      exact h i (by omega)
    rw [reserve,reserve,miss,if_pos p]
    decide
  | succ k ih =>
    have c := price h a
    have d := Nat.mul_le_mul_right (134^k) c
    rw [reserve,reserve]
    by_cases p : Prefix x 10
    · have y : Prefix x 9 := fun i l => p _ (by omega)
      obtain ⟨m,_,v⟩ := sooner y a
      have q : up x 2=true := p 9 (by decide)
      cases m with
      | zero =>
        exact False.elim (Bool.noConfusion (q.symm.trans v.2))
      | succ m =>
        have r := ih (above y) v
        rw [commute] at r
        rw [if_pos (advance p),if_pos y]
        have f : miss x (k+1)=miss (up x) k := by
          unfold miss
          simp only [lift,show span (k+1)=span k+7 by unfold span;omega]
        rw [f]
        rw [toll,if_pos p,Nat.add_zero] at d
        omega
    · rw [toll,if_neg p,Nat.succ_mul] at d
      have b : miss x (k+1)≤1 := by unfold miss;split <;> omega
      by_cases z : Prefix (run x 4) 9
      · rw [if_pos z]
        have e := capReserve k (above z)
        omega
      rw [if_neg z]
      have e := Nat.pow_pos (n:=k) (by decide : 0<134)
      omega

theorem total (k : Nat) (h : Head x) (a : trip x n) : count x k n ≤ reserve x k := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have u := ih (h.next (a.1 0 (by omega))) (rest a)
    have e := debit k h a
    rw [count]
    omega

theorem bound (k : Nat) (h : Head x) (a : trip x n) : count x k n < 134^k :=
  Nat.lt_of_le_of_lt (total k h a) (capReserve k h)

end Rule30.Quick.Seven.Library.Steer.Picket.Vault
