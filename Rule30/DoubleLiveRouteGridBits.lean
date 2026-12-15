import Rule30.TwoResidueShape
import Rule30.DoubleLiveRouteRead
import Rule30.TwoHalveInput

/-!
A fixed packet for an arbitrary finite two-register table. Two raw
status bits, a halt marker and the current label precede six gated
binary words. Each word is an AND of a program word and a unary
test replicated across its bit positions. Exactly one word is
nonzero for every nonhalt, identifying the move and successor.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)

def bits (m : Nat) := (m+1).log2+1
def span (m : Nat) := 4+7*bits m

def bit (n : Nat) : Nat → Bool
  | 0 => decide (n%2=1)
  | i+1 => bit (n/2) i

def number (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | w+1 => (f 0).toNat+2*number (fun i => f (i+1)) w

theorem number_eq {n w : Nat} {f : Nat → Bool} (l : n<2^w)
    (h : ∀ i<w, f i=bit n i) : number f w=n := by
  induction w generalizing n f with
  | zero => rw [number];simp at l;omega
  | succ w ih =>
    rw [Nat.pow_succ] at l
    rw [number,h 0 (Nat.succ_pos _),bit,ih (n:=n/2) (by omega)
      (fun i b => h (i+1) (by omega))]
    by_cases e : n%2=1
    · rw [decide_eq_true e];simp;omega
    rw [decide_eq_false e];simp;omega

theorem number_congr {w : Nat} {f g : Nat → Bool} (e : ∀ i<w, f i=g i) :
    number f w=number g w := by
  induction w generalizing f g with
  | zero => rfl
  | succ w ih =>
    rw [number,number,e _ (Nat.succ_pos w),ih (f:=fun i => f (i+1))
      (g:=fun i => g (i+1)) (fun i b => e _ (by omega))]

theorem bit_zero (i : Nat) : bit 0 i=false := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

variable {m : Nat}

theorem fits {n : Nat} (l : n≤m+1) : n<2^bits m :=
  Nat.lt_of_le_of_lt l Nat.lt_log2_self

/-- Codes 0,1 increment X,Y. Codes 2,3 are the positive and
zero exits of DECJZ X. Codes 4,5 are the exits of DECJZ Y. -/
def target (op : Instr (Label m)) (d : Nat) : Nat :=
  match op with
  | .incX q => if d=0 then q.val+1 else 0
  | .incY q => if d=1 then q.val+1 else 0
  | .decX a b => if d=2 then a.val+1 else if d=3 then b.val+1 else 0
  | .decY a b => if d=4 then a.val+1 else if d=5 then b.val+1 else 0
  | .halt => 0

def rail (x y : Bool) : Nat → Bool
  | 2 => x
  | 3 => !x
  | 4 => y
  | 5 => !y
  | _ => true

def vote (op : Instr (Label m)) (x y : Bool) (d : Nat) :=
  if rail x y d then target op d else 0

def edge (op : Instr (Label m)) (x y : Bool) : Option (Nat × Nat) :=
  match op with
  | .incX q => some (0,q.val)
  | .incY q => some (1,q.val)
  | .decX a b => if x then some (2,a.val) else some (3,b.val)
  | .decY a b => if y then some (4,a.val) else some (5,b.val)
  | .halt => none

theorem vote_eq (op : Instr (Label m)) (x y : Bool) (d : Nat) :
    vote op x y d=match edge op x y with
    | none => 0
    | some (i,q) => if d=i then q+1 else 0 := by
  cases op <;> simp only [vote,target,edge]
  · by_cases e : d=0 <;> simp [e,rail]
  · by_cases e : d=1 <;> simp [e,rail]
  · cases x <;> by_cases a : d=2 <;> by_cases b : d=3 <;> simp_all [rail]
  · cases y <;> by_cases a : d=4 <;> by_cases b : d=5 <;> simp_all [rail]
  simp

theorem vote_fit (op : Instr (Label m)) (x y : Bool) (d : Nat) :
    vote op x y d<2^bits m := by
  apply fits
  unfold vote target
  split
  · cases op <;> repeat' first | split | omega
  omega

def select (v : Nat → Nat) : Option (Nat × Nat) :=
  ((List.range 6).find? (fun i => decide (0<v i))).map (fun i => (i,v i-1))

theorem select_eq (op : Instr (Label m)) (x y : Bool) {v : Nat → Nat}
    (h : ∀ d<6, v d=vote op x y d) : select v=edge op x y := by
  rw [select]
  cases e : (List.range 6).find? (fun i => decide (0<v i)) with
  | none =>
    have g : ∀ i<6, vote op x y i=0 := by
      intro i l
      have a := List.find?_eq_none.mp e i (List.mem_range.mpr l)
      simp only [h i l,decide_eq_true_eq] at a
      omega
    cases w : edge op x y with
    | none => rfl
    | some p =>
      obtain ⟨d,j⟩ := p
      have l : d<6 := by
        cases op <;> cases x <;> cases y <;> simp [edge] at w <;> omega
      have a := g d l
      rw [vote_eq,w] at a
      simp at a
  | some i =>
    have l := List.mem_range.mp (List.mem_of_find?_eq_some e)
    have g := List.find?_some e
    simp only [decide_eq_true_eq] at g
    change some (i,v i-1)=_
    rw [h i l,vote_eq] at g ⊢
    cases w : edge op x y with
    | none => rw [w] at g;exact False.elim (Nat.lt_irrefl _ g)
    | some p =>
      obtain ⟨d,j⟩ := p
      rw [w] at g
      simp only at g
      by_cases a : i=d
      · subst i;simp
      simp [a] at g

end Rule30.Two.Grid
