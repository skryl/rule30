import Rule30.TwinRelayPeriod

/-!
The initial right boundary is fixed. Entering stage k after three
scans per earlier instruction, one raw bit holds the complemented
state. All remaining instructions are independent of that bit.
-/
namespace Rule30.Twin.Loop
open RingScan

def input (p : Script) (v : Bool) : Tape := fun i =>
  if i<5 then decide (i=0 ∨ i=3 ∨ i=4)
  else if i<9 then command v (i-5)
  else stream p (i-9)

def address (n : Nat) := 5+71*n

def eval (p : Script) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => (p k).act (eval p v k)

def stage (p : Script) (v : Bool) (k : Nat) := passes (input p v) (3*k)

variable (p : Script) (v : Bool)

theorem begin_run : Entry (input p v) 5 v (stream p) := by
  constructor
  · exact (movement _ _ 0 5 empty rfl (fun j h => by
      rw [Nat.zero_add,input,if_pos h])).trans initial
  · intro j h
    rw [input,if_neg (by omega),if_pos (by omega),show 5+j-5=j by omega]
  funext j
  rw [drop,input,if_neg (by omega),if_neg (by omega),show 5+4+j-9=j by omega]

theorem step_at (k : Nat) : address (k+1)=address k+71 := by
  unfold address;omega

theorem later (k : Nat) : stage p v (k+1)=passes (stage p v k) 3 := by
  rw [stage,stage,Nat.mul_succ,passes_add]

theorem invariant (k : Nat) :
    Entry (stage p v k) (address k) (eval p v k) (stream (shift p k)) := by
  induction k with
  | zero =>
    rw [show shift p 0=p by funext j;rw [shift,Nat.zero_add]]
    exact begin_run p v
  | succ k ih =>
    rw [shifted] at ih
    rw [step_at,later,eval]
    exact ih.transfer

theorem running (k : Nat) : Entry (stage p v k) (address k) (eval p v k)
    (attach (p k) (stream (shift p (k+1)))) := by
  have h := invariant p v k
  rw [shifted] at h
  exact h

theorem answers (k : Nat) :
    stage p v k (address k)=(!eval p v k) ∧
    stage p v (k+1) (address k+45)=eval p v (k+1) ∧
    stage p v (k+1) (address k+11)=(p k).live (eval p v k) := by
  have a := running p v k
  rw [later]
  exact ⟨a.bit,a.after.2⟩

theorem same_input (a b : Bool) :
    input p b=replace (input p a) 5 (!b) := by
  funext i
  by_cases e : i=5
  · subst i;rfl
  rw [replace,if_neg e,input,input]
  by_cases h : i<5
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  by_cases f : i<9
  · rw [if_pos f,if_pos f]
    match i with
    | 6 | 7 | 8 => rfl
    | 0 | 1 | 2 | 3 | 4 | 5 | _+9 => omega
  rw [if_neg f,if_neg f]

theorem identical_later {q : Script} (a b : Bool) (n : Nat)
    (h : ∀ k≥n,p k=q k) :
    ∀ i≥9+77*n,input p a i=input q b i := by
  intro i hi
  rw [input,input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact agrees_forever n h _ (by omega)

end Rule30.Twin.Loop
