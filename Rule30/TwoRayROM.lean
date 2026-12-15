import Rule30.TwoRayOnline

/-!
A self-delimiting finite program in raw cells. The first one gives
m, the largest label. Each instruction then has three tag bits and
two target fields of m bits. An all-zero field addresses label m.
The layout is independent of the active label and register values.
-/
namespace Rule30.Two.Ray.ROM
open Arithmetic
variable {m : Nat}

def span (m : Nat) := 3+2*m
def length (m : Nat) := m+1+span m*(m+1)

def dec : Instr (Label m) → Bool
  | .decX _ _ | .decY _ _ => true
  | _ => false

def dst (op : Instr (Label m)) (zero : Bool) : Label m :=
  match op with
  | .halt => ⟨0,by omega⟩
  | .incX a | .incY a => a
  | .decX a b | .decY a b => if zero then b else a

def line (op : Instr (Label m)) : Tape
  | 0 => done op
  | 1 => dec op
  | 2 => selects op
  | j+3 =>
    if j<m then decide (j=(dst op false).val) else decide (j-m=(dst op true).val)

def entry (p : Table m) (k j : Nat) := if h : k≤m then line (p ⟨k,Nat.lt_succ_of_le h⟩) j else false

def bits (p : Table m) : Tape := fun i =>
  if i≤m then decide (i=m)
  else entry p ((i-(m+1))/span m) ((i-(m+1))%span m)

def address (q : Label m) (i : Nat) := m+1+(span m*q.val+i)

theorem placed (p : Table m) (q : Label m) (i : Nat) (l : i<span m) :
    address q i<length m ∧ bits p (address q i)=line (p q) i := by
  have a := Nat.mul_le_mul_left (span m) (Nat.le_of_lt_succ q.isLt)
  constructor
  · unfold length address
    rw [Nat.mul_succ]
    omega
  rw [bits,address,if_neg (by omega),Nat.add_sub_cancel_left,
    Nat.mul_add_div (show 0<span m by omega),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l,entry,dif_pos (by omega)]

def takeLabel (w : Tape) (m : Nat) : Label m :=
  ⟨Odometer.first w m,Nat.lt_succ_of_le (Odometer.first_spec w m).1⟩

theorem take_eq {w : Tape} (q : Label m)
    (h : ∀ j<m, w j=decide (j=q.val)) : takeLabel w m=q := by
  apply Fin.ext
  change Odometer.first w m=q.val
  obtain ⟨l,f,e⟩ := Odometer.first_spec w m
  by_cases a : q.val<Odometer.first w m
  · have n : w q.val=true := (h q.val (by omega)).trans (decide_eq_true rfl)
    have u : w q.val=false := f q.val a
    rw [n] at u
    contradiction
  by_cases b : Odometer.first w m<q.val
  · have u := e ((h _ (by omega)).trans (decide_eq_false (by omega)))
    omega
  omega

def decode (w : Tape) (m : Nat) : Table m := fun q =>
  let a := fun j => w (address q j)
  let b := takeLabel (fun i => a (i+3)) m
  let c := takeLabel (fun i => a (m+i+3)) m
  if a 0 then .halt
  else if a 1 then (if a 2 then .decX b c else .decY b c)
  else (if a 2 then .incX b else .incY b)

theorem recover {p : Table m} {w : Tape} (a : Agree (length m) w (bits p)) :
    decode w m=p := by
  funext q
  have get (i : Nat) (l : i<span m) : w (address q i)=line (p q) i :=
    (a _ (placed p q i l).1).trans (placed p q i l).2
  have b : takeLabel (fun i => w (address q (i+3))) m=dst (p q) false := by
    apply take_eq
    intro j l
    rw [get _ (by unfold span;omega),line,if_pos l]
  have c : takeLabel (fun i => w (address q (m+i+3))) m=dst (p q) true := by
    apply take_eq
    intro j l
    rw [get _ (by unfold span;omega),line,if_neg (by omega),Nat.add_sub_cancel_left]
  simp only [decode,b,c,get 0 (by unfold span;omega),get 1 (by unfold span;omega),
    get 2 (by unfold span;omega)]
  cases p q <;> rfl

theorem header {p : Table m} {w : Tape} (a : Agree (length m) w (bits p))
    {fuel : Nat} (l : m≤fuel) : Odometer.first w fuel=m := by
  have u (i : Nat) (b : i≤m) : w i=decide (i=m) := by
    rw [a i (by unfold length;omega),bits,if_pos b]
  obtain ⟨g,f,e⟩ := Odometer.first_spec w fuel
  by_cases v : m<Odometer.first w fuel
  · have d : w m=false := f _ v
    rw [u m (by omega),decide_eq_true rfl] at d
    contradiction
  by_cases b : Odometer.first w fuel<m
  · have := e ((u _ (by omega)).trans (decide_eq_false (by omega)))
    omega
  omega

end Rule30.Two.Ray.ROM
