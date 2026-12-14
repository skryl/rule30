import Rule30.TwinSelect
import Rule30.TwinOverride

/-!
An eight-bit trailer converts the final accumulator into a tail of
identical bits. The other branch activates one scan later.
-/
namespace Rule30.Twin
open RingScan RingScan.Carry

def track (x : Tape) (i : Nat) : Triple :=
  ⟨state x i,state (scan x) i,state (scan (scan x)) i⟩

def ender : Nat → Bool
  | 0 | 2 | 3 | 4 | 6 | 7 => true
  | _ => false

def trailer (x : Tape) (b : Nat) : Tape := fun i =>
  if i<b then x i else ender (i-b)

def tailState (v : Bool) : Nat → Triple
  | 0 => ready v
  | i+1 => joint (tailState v i) (ender i)

def fourth (r : Carry) : Nat → Carry
  | 0 => r
  | i+1 => (fourth r i).next (tailState false (i+1)).z.bit

theorem endCheck (v : Bool) (r : Carry) :
    tailState v 8=⟨cold,cold,if v then hot else cold⟩ ∧ fourth r 8=hot := by
  cases v <;> cases r <;> decide

variable {x : Tape} {b : Nat} {v : Bool}

theorem saved_prefix (x : Tape) (b r i : Nat) (a : i<b) :
    passes (trailer x b) r i=passes x r i := by
  induction r generalizing i with
  | zero => exact if_pos a
  | succ r ih =>
    rw [passes,passes]
    exact same_prefix (fun _ h => ih _ h) i a

theorem saved (x : Tape) (b r : Nat) :
    state (passes (trailer x b) r) b=state (passes x r) b :=
  before (saved_prefix x b r)

theorem recorded (h : track x b=ready v) (k : Nat) :
    track (trailer x b) (b+k)=tailState v k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,track]
    rw [tailState,←h,track]
    have a : state (scan (trailer x b)) b=state (scan x) b := saved x b 1
    have u : state (scan (scan (trailer x b))) b=state (scan (scan x)) b := saved x b 2
    have w : state (trailer x b) b=state x b := saved x b 0
    rw [a,u,w]
  | succ k ih =>
    rw [← Nat.add_assoc,tailState,← ih]
    unfold track
    have a : trailer x b (b+k)=ender k := by rw [trailer,if_neg (by omega),show b+k-b=k by omega]
    rw [state,state,state,scan,scan,state,state,scan,state,a]
    rfl

theorem fourth_state (h : track x b=ready false) (k : Nat) :
    state (passes (trailer x b) 3) (b+k)=fourth (state (passes (trailer x b) 3) b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,state,ih,fourth,← recorded h]
    rfl

theorem constant (x : Tape) (j : Nat) (z : Bool)
    (q : ∀ i≥j,x i=false) (key : state x j=if z then hot else cold) :
    ∀ i≥j,scan x i=z := by
  have a (k : Nat) : state x (j+k)=if z then hot else cold := by
    induction k with
    | zero => exact key
    | succ k ih =>
      rw [← Nat.add_assoc,state,ih,q _ (by omega)]
      cases z <;> rfl
  intro i hi
  rw [scan,show i+1=j+(i+1-j) by omega,a]
  cases z <;> rfl

theorem quiet (x : Tape) (b : Nat) : ∀ i≥b+8,trailer x b i=false := by
  intro i hi
  rw [trailer,if_neg (by omega)]
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 8≤i-b by omega)
  rw [e,Nat.add_comm 8]
  rfl

theorem released (h : track x b=ready v) :
    ∀ i≥b+8,passes (trailer x b) 3 i=v := by
  have a := (recorded h 8).trans (endCheck v cold).1
  have q := constant _ _ false (quiet x b) (congrArg Triple.x a)
  have r := constant _ _ false q (congrArg Triple.y a)
  exact constant _ _ v r (congrArg Triple.z a)

theorem delayed (h : track x b=ready false) :
    ∀ i≥b+8,passes (trailer x b) 4 i=true :=
  constant _ _ true (released h) ((fourth_state h 8).trans (endCheck false _).2)

end Rule30.Twin
