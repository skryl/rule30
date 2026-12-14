import Rule30.ForwardBorrowArithmetic

/-!
Two independent binary words and a single intervening pair. The
first word is decremented. The intervening pair starts its last
write at 11 regardless of the outcome. Its high cell records
whether the old first word was zero and selects whether the second
word is decremented.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script select toggle)

def trigger : Pair := ⟨true,false⟩
def alarm (x : Tape) (n j : Nat) := (result x n j).b

theorem gate (s : Bool) :
    middle s trigger=⟨true,true⟩ ∧ update s trigger=⟨s,!s⟩ := by
  cases s <;> exact ⟨rfl,rfl⟩

variable (h : Pair) (p : Script) (n : Nat) {i k l : Nat}

theorem trigger_step (t : p i=trigger) :
    let x := seed h p
    read (atTime x (rawDate n (i+1))) (port i)=⟨true,true⟩ ∧
    result x n i=⟨signal x n i,!signal x n i⟩ ∧
    signal x n (i+1)=alarm x n i ∧ alarm x n i=(!signal x n i) := by
  have z := high h p n i (by rw [t];rfl)
  dsimp only [alarm]
  rw [z,counted,passing,seen,t,(gate _).1,(gate _).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem zero_input (a : Guard p i k) (t : p (i+k)=trigger)
    (u : signal (seed h p) n i=false) :
    let x := seed h p
    alarm x n (i+k)=true ↔ word (input x n) i k=0 := by
  have b := underflow h p n a
  dsimp only at b ⊢
  rw [u] at b
  rw [(trigger_step h p n t).2.2.2]
  simpa using b

theorem zero_output (a : Guard p i k) (t : p (i+k)=trigger)
    (u : signal (seed h p) n i=false) :
    let x := seed h p
    alarm x n (i+k)=true ↔ word (result x n) i k+1=2^k := by
  have b := physical_balance h p n a
  have q := zero_input h p n a t u
  have v := valid (input (seed h p) n) i k
  dsimp only [borrow] at b q ⊢
  rw [u,← (trigger_step h p n t).2.2.2] at b
  cases e : alarm (seed h p) n (i+k) <;> rw [e] at b q <;> simp at b q ⊢ <;> omega

theorem branch (a : Guard p i k) (t : p (i+k)=trigger)
    (b : Guard p (i+k+1) l) (u : signal (seed h p) n i=false) (m : 0<l) :
    let x := seed h p
    let j := i+k+1
    (word (result x n) j l=word (input x n) j l ↔ word (input x n) i k=0) ∧
    (word (input x n) i k=0 → ∀ r,j≤r → r<j+l → result x n r=input x n r) ∧
    (word (input x n) i k≠0 →
      word (result x n) j l+1=word (input x n) j l+2^l*borrow x n (j+l)) := by
  have q := zero_input h p n a t u
  have v := (trigger_step h p n t).2.2.1
  have z := no_change h p n b m
  dsimp only at q z ⊢
  rw [v,q] at z
  refine ⟨z,fun w => held h p n b (v.trans (q.mpr w)),?_⟩
  intro w
  have e : signal (seed h p) n (i+k+1)=false := by
    rw [v]
    simpa using mt q.mp w
  have f := physical_balance h p n b
  dsimp only [borrow] at f
  rw [e] at f
  exact f

/-- A substitution of the two intermediate cells changes the following
choice precisely when it changes the high cell. The low cell is free. -/
theorem routed_trigger (t : p i=trigger) (r : Pair) :
    let y := atTime (write (atTime (seed h p) (rawDate n (i+1))) (port i) r)
      (firstDate n (i+1)-rawDate n (i+1))
    read y (port i)=toggle (address h p i) r ∧
    y (port i+53)=(read y (port i)).b ∧ First y (i+1) (read y (port i)).b (p (i+1)) := by
  rw [(overlap n i).1,(overlap n i).2]
  exact routed h p (show n+3*i+3<n+3*i+4 by omega) (by omega) (by rw [t];rfl) r

end Rule30.Twin.Dual.Borrow
