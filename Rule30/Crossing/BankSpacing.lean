import Rule30.Crossing.BankCarry

namespace Rule30.PhaseReader.Memory.Route.Banks
open Switch (Pair)

def lag (k : Nat) := 2^(2*span (k+1))
def slot : Nat → Nat
  | 0 => 0
  | n+1 => slot n + lag (slot n)

def padding (i : Nat) := List.replicate (lag (slot i)-1) ((true,true) : Pair)
def expand (i : Nat) : List Pair → List Pair
  | [] => []
  | p::ps => p :: (padding i ++ expand (i+1) ps)

theorem mod_three (n : Nat) : ∃ m : Nat, 2^(2*n) = 3*m+1 := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨4*m+1,?_⟩
    rw [Nat.mul_succ,Nat.pow_add,h,show 2^2=4 by decide];omega

theorem filled (s : Pair) (m : Nat) :
    phase (send s (List.replicate (3*m) (true,true))) = phase s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [show 3*(m+1)=3*m+2+1 by omega,List.replicate_succ,List.replicate_succ,
      List.replicate_succ,send,send,send,ih]
    obtain ⟨u,v⟩ := s
    cases u <;> cases v <;> decide

theorem merge (s t p : Pair) (h : phase s = phase t) : route s p = route t p := by
  obtain ⟨u,v⟩ := s
  obtain ⟨a,b⟩ := t
  obtain ⟨c,d⟩ := p
  cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> cases d <;>
    revert h <;> decide

theorem through (s : Pair) (i : Nat) : phase (send s (padding i)) = phase s := by
  obtain ⟨m,h⟩ := mod_three (span (slot i+1))
  rw [padding,lag,h,Nat.add_sub_cancel]
  exact filled s m

theorem kept (s t : Pair) (h : phase s=phase t) (ps : List Pair) :
    phase (send s ps) = phase (send t ps) := by
  cases ps with
  | nil => exact h
  | cons p ps => rw [send,send,merge s t p h]

theorem expanded (s : Pair) (i : Nat) (ps : List Pair) :
    phase (send s (expand i ps)) = phase (send s ps) := by
  induction ps generalizing i s with
  | nil => rfl
  | cons p ps ih =>
    rw [expand,send,send,send_append]
    exact (kept _ _ (through (route s p) i) _).trans (ih _ _)

theorem expanded_length (i : Nat) (ps : List Pair) :
    slot i+(expand i ps).length = slot (i+ps.length) := by
  induction ps generalizing i with
  | nil => simp [expand]
  | cons p ps ih =>
    have q := ih (i+1)
    have lt : 0 < lag (slot i) := Nat.pow_pos (by decide)
    rw [slot] at q
    rw [expand,List.length_cons,List.length_append,padding,List.length_replicate,
      List.length_cons,show i+(ps.length+1)=i+1+ps.length by omega]
    omega

theorem expanded_append (i : Nat) (as bs : List Pair) :
    expand i (as++bs) = expand i as ++ expand (i+as.length) bs := by
  induction as generalizing i with
  | nil => simp [expand]
  | cons p as ih =>
    rw [List.cons_append,expand,expand,ih,List.cons_append,List.append_assoc,List.length_cons,
      show i+(as.length+1) = i+1+as.length by omega]

theorem earlier {i j : Nat} (le : i ≤ j) : slot i ≤ slot j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [slot];omega

theorem divides {i j : Nat} (le : i ≤ j) :
    period (slot i+1) ∣ 28*(slot j-slot i) := by
  induction le with
  | refl => simp
  | @step n le ih =>
    have lt := earlier le
    have d : period (slot i+1) ∣ lag (slot n) :=
      Nat.pow_dvd_pow 2 (by unfold span;omega)
    rw [slot,show slot n+lag (slot n)-slot i=slot n-slot i+lag (slot n) by omega,
      Nat.mul_add]
    exact Nat.dvd_add ih (Nat.dvd_trans d (Nat.dvd_mul_left _ _))

end Rule30.PhaseReader.Memory.Route.Banks
