import Rule30.TwoRayHead

/-!
A raw instruction packet and two interleaved unary registers. The
data words are self-delimiting. A low cell ends its own register.
Higher cells beyond that terminator are unconstrained, so there is
no fixed maximum precision. The first data bits are in the gate.
-/
namespace Rule30.Two.Ray
open Arithmetic
open Transit.Post (ray)
variable {m : Nat}

abbrev Label (m : Nat) := Fin (m+1)
abbrev Table (m : Nat) := Label m → Instr (Label m)
abbrev State (m : Nat) := Config (Label m)

def selects : Instr (Label m) → Bool
  | .incX _ | .decX _ _ => true
  | _ => false

def done : Instr (Label m) → Bool
  | .halt => true
  | _ => false

def unary (n : Nat) : Tape := fun j => decide (j<n)

def pack (p : Table m) (q : Label m) (a b : Tape) : Tape
  | 0 => true
  | 1 => a 0
  | 2 => true
  | 3 => selects (p q)
  | 4 => b 0
  | 5 => false
  | 6 => done (p q)
  | k+7 =>
    if k≤m then decide (k=q.val)
    else
      let j := k-(m+1)
      if j%2=0 then a (j/2+1) else b (j/2+1)

def code (p : Table m) (c : State m) := pack p c.pc (unary c.x) (unary c.y)

def size (c : State m) := 8+m+2*max c.x c.y

def raw (z : Row) : Tape := fun i => z (ray i)

def Holds (p : Table m) (c : State m) (t : Nat) :=
  Agree (size c) (raw (bank t)) (code p c)

def index (m : Nat) (x : Bool) : Nat → Nat
  | 0 => if x then 1 else 4
  | i+1 => m+1+(2*i+(if x then 0 else 1))+7

def count (c : State m) (x : Bool) := if x then c.x else c.y

theorem select_bit (p : Table m) (q : Label m) (a b : Tape) (x : Bool) (i : Nat) :
    pack p q a b (index m x i)=(if x then a else b) i := by
  cases i with
  | zero => cases x <;> rfl
  | succ i =>
    cases x <;>
      simp only [index,pack,Bool.false_eq_true,if_false,if_true,
        if_neg (show ¬m+1+(2*i+1)≤m by omega),if_neg (show ¬m+1+(2*i+0)≤m by omega),
        Nat.add_sub_cancel_left,show (2*i+1)%2=1 by omega,
        show (2*i+1)/2=i by omega,show (2*i+0)%2=0 by omega,
        show (2*i+0)/2=i by omega,Nat.one_ne_zero]

theorem before (c : State m) (x : Bool) {i : Nat} (l : i≤count c x) :
    index m x i<size c := by
  cases i <;> cases x <;> simp [count,index,size] at * <;> omega

def lane (m : Nat) (x : Bool) (z : Row) : Nat → Bool
  | 0 => raw z (index m x 0)
  | i+1 => lane m x z i && raw z (index m x (i+1))

def label (m : Nat) (z : Row) : Label m :=
  let a := fun i => raw z (i+7)
  ⟨Odometer.first a m, Nat.lt_succ_of_le (Odometer.first_spec a m).1⟩

variable {p : Table m} {c : State m} {t : Nat}

theorem Holds.one (h : Holds p c t) (i : Nat) (l : i≤m) :
    raw (bank t) (i+7)=decide (i=c.pc.val) := by
  rw [h _ (by unfold size;omega),code,pack,if_pos l]

theorem Holds.label (h : Holds p c t) : Ray.label m (bank t)=c.pc := by
  apply Fin.ext
  let f := fun i => raw (bank t) (i+7)
  change Odometer.first f m=c.pc.val
  obtain ⟨l,z,e⟩ := Odometer.first_spec f m
  by_cases u : c.pc.val<Odometer.first f m
  · have a : f c.pc.val=true := (h.one _ (by omega)).trans (decide_eq_true rfl)
    have b : f c.pc.val=false := z _ u
    exact False.elim (by rw [a] at b;contradiction)
  by_cases d : Odometer.first f m=c.pc.val
  · exact d
  have b := e ((h.one _ l).trans (decide_eq_false d))
  omega

theorem Holds.bit (h : Holds p c t) (x : Bool) {i : Nat} (l : i≤count c x) :
    raw (bank t) (index m x i)=unary (count c x) i := by
  rw [h _ (before c x l),code,select_bit]
  cases x <;> rfl

theorem Holds.lane (h : Holds p c t) (x : Bool) :
    Ray.lane m x (bank t)=unary (count c x) := by
  funext i
  induction i with
  | zero => exact h.bit x (Nat.zero_le _)
  | succ i ih =>
    rw [Ray.lane,ih]
    by_cases a : i<count c x
    · rw [h.bit x a,unary,decide_eq_true a,Bool.true_and]
    rw [unary,unary,decide_eq_false a,decide_eq_false (by omega),Bool.false_and]

theorem Holds.gate (h : Holds p c t) :
    Gate (bank t) (unary c.x 0) (unary c.y 0) (selects (p c.pc)) := by
  have f (i : Nat) (l : i<7) : bank t (ray i)=code p c i := h i (by unfold size;omega)
  have g := Ray.gate t (f 0 (by decide)) (f 2 (by decide)) (f 5 (by decide))
  rw [f 1 (by decide),f 4 (by decide),f 3 (by decide)] at g
  exact g

theorem Holds.halt (h : Holds p c t) : bank t (ray 6)=true ↔ stopped p c := by
  have a : bank t (ray 6)=done (p c.pc) := h 6 (by unfold size;omega)
  rw [a,stopped]
  cases p c.pc <;> simp [done]

end Rule30.Two.Ray
