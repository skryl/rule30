import Rule30.CopperGuardTimerResult

/-!
Both sampled bits matter. For nonterminal reads the lowest
two timing digits at the current rank identify the original
head. Thus even arbitrary changes to the appendant or second
sample cannot undo a head reversal. Reversing the second bit
alone changes the next appointment by exactly four rank units.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (pop body)
open Queue.Fast (Clock)

theorem remainder {k n : Nat} {b : Bool} (h : stop k n b≠true) (q : Bool) (v : Word) :
    wait k n b q v%2^(k+2)=pop k b := by
  have a : 2^(k+2)≤residual k n b := by
    exact Nat.le_of_not_gt (fun e => h (decide_eq_true e))
  have d : 2^(k+2) ∣ factor k n b := Nat.pow_dvd_pow _
    ((Nat.le_log2 (by have := Nat.two_pow_pos (k+2);omega)).mpr a)
  obtain ⟨m,z⟩ := d
  have f : pop k b<2^(k+2) := by
    rw [pop,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by split <;> decide) (Nat.two_pow_pos _)
  rw [wait,z,Nat.mul_assoc]
  rcases choice k b n q with e|e
  · rw [e,Nat.add_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt f]
  rw [e,Nat.add_mod_right,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt f]

theorem flipped (k n : Nat) (b q : Bool) (v : Word) :
    wait k n b (!q) v=wait k n b q v+2^(k+2) ∨
    wait k n b q v=wait k n b (!q) v+2^(k+2) := by
  have h := reverse k b n q
  have x := choice k b n q
  have y := choice k b n (!q)
  unfold wait
  omega

variable (c : Clock) (s : List Nat) {f g : Nat → Row} {k n d : Nat}

theorem digit (e : command c s f k n=some d) :
    d%2^(k+2)=pop k (head c f k n) := by
  rw [command] at e
  split at e
  · contradiction
  rename_i h
  obtain rfl := Option.some.inj e
  exact remainder h _ _

theorem changes (e : command c s f k n=some d) (h : head c f k n≠head c g k n) :
    command c s g k n≠some d := by
  intro y
  have a := (digit c s e).symm.trans (digit c s y)
  rw [pop,pop,Bool.eq_not_of_ne h] at a
  have := Nat.two_pow_pos k
  cases q : head c g k n <;> simp [q] at a <;> omega

theorem difference (e : command c s f k n=some d)
    (a : g n=f n) (h : nextBit c g k n (head c f k n)≠nextBit c f k n (head c f k n)) :
    ∃ r, command c s g k n=some r ∧ (r=d+2^(k+2) ∨ d=r+2^(k+2)) := by
  rw [command] at e ⊢
  have t : head c g k n=head c f k n := by rw [head,head,a]
  have l (b : Bool) : output c s g k n b=output c s f k n b := by rw [output,output,a]
  rw [t]
  split at e
  · contradiction
  rename_i j
  obtain rfl := Option.some.inj e
  rw [if_neg j,l,Bool.eq_not_of_ne h]
  exact ⟨_,rfl,flipped ..⟩

end Rule30.Copper.GuardTimer
