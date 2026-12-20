import Rule30.SelectorRun

/-!
A three-gate sequence checks one literal in either polarity.
The initial constant pins select a sign. Exactly one of the two
remaining positions receives the raw bit b. Both signs cost 33
pulses and 588 rays. A completed product saves a pulse precisely
when all of its comparisons succeeded, then the carry resets.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def cellTest (want b : Bool) (s : Tape) :=
  fast false (slow (if want then true else !b) (fast (if want then !b else false) s))

theorem test (want b : Bool) (hn : 2≤n) (h : Running x n i c)
    (p : drop x n=cellTest want b s) :
    Running x (n+588) (i+33) (c && (b==want)) ∧ drop x (n+588)=s := by
  unfold cellTest at p
  obtain ⟨a,f⟩ := run_fast hn h p
  obtain ⟨u,g⟩ := run_slow (by omega) a f
  obtain ⟨z,y⟩ := run_fast (by omega) u g
  have id : (!((!c && !false) || !(if want then true else !b)) &&
      !(if want then !b else false))=(c && (b==want)) := by
    cases c <;> cases want <;> cases b <;> rfl
  rw [id] at z
  exact ⟨z,y⟩

def reset (s : Tape) := Write.slot true (slow false s)

theorem clear (hn : 2≤n) (h : Running x n i c) (p : drop x n=reset s) :
    Running x (n+384) (i+(21+(!c).toNat)) true ∧ drop x (n+384)=s := by
  unfold reset at p
  obtain ⟨r,f⟩ := run_credit hn h p
  obtain ⟨z,y⟩ := run_slow (by omega) r f
  have e : (c || !false)=true := by cases c <;> rfl
  rw [e,show i+(8+(plus true c).toNat)+13=i+(21+(!c).toNat) by
    cases c <;> rfl] at z
  exact ⟨z,y⟩

variable {α : Type}

abbrev Product (α : Type) := List (α × Bool)

def agrees (v : α → Bool) (a : Product α) := a.all fun p => v p.1 == p.2

def factors (v : α → Bool) : Product α → Tape → Tape
  | [],s => s
  | (q,w)::a,s => cellTest w (v q) (factors v a s)

theorem multiply (v : α → Bool) (a : Product α) (hn : 2≤n) (h : Running x n i c)
    (p : drop x n=factors v a s) :
    Running x (n+588*a.length) (i+33*a.length) (c && agrees v a) ∧
      drop x (n+588*a.length)=s := by
  induction a generalizing n i c with
  | nil => simpa [agrees,factors] using And.intro h p
  | cons e a ih =>
    obtain ⟨q,w⟩ := e
    rw [factors] at p
    obtain ⟨r,u⟩ := test w (v q) hn h p
    have z := ih (by omega) r u
    rw [List.length_cons,show n+588*(a.length+1)=n+588+588*a.length by omega,
      show i+33*(a.length+1)=i+33+33*a.length by omega]
    simpa only [agrees,List.all_cons,Bool.and_assoc] using z

def lengthOf (k : Nat) := 588*k+384
def pulses (k : Nat) := 33*k+22

theorem term (v : α → Bool) (a : Product α) (hn : 2≤n) (h : Running x n i true)
    (p : drop x n=factors v a (reset s)) :
    ∃r, r+(agrees v a).toNat=i+pulses a.length ∧
      Running x (n+lengthOf a.length) r true ∧ drop x (n+lengthOf a.length)=s := by
  obtain ⟨z,t⟩ := multiply v a hn h p
  rw [Bool.true_and] at z
  have g := clear (by omega) z t
  rw [Nat.add_assoc n] at g
  refine ⟨_,?_,g⟩
  unfold pulses
  cases agrees v a <;> simp <;> omega

end Rule30.Selector
