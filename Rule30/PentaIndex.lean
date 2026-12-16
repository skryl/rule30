import Rule30.PentaKey

/-! A binary address selects a programmed word. The first selector
accepts the carry and every remaining selector accepts one address bit. -/
namespace Rule30.Penta

def bits : Nat → Nat → List Bool
  | 0,_ => []
  | d+1,k => decide (k%2=1)::bits d (k/2)

def value : List Bool → Nat
  | [] => 0
  | b::w => b.toNat+2*value w

theorem bits.size (d k : Nat) : (bits d k).length=d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [bits,List.length_cons,ih]

theorem bits.exact (d k : Nat) (h : k<2^d) : value (bits d k)=k := by
  induction d generalizing k with
  | zero =>
    rw [Nat.pow_zero] at h
    exact (show 0=k by omega)
  | succ d ih =>
    rw [Nat.pow_succ] at h
    rw [bits,value,ih _ (by omega)]
    by_cases f : k%2=1
    · rw [decide_eq_true f,Bool.toNat_true];omega
    rw [decide_eq_false f,Bool.toNat_false];omega

theorem sizePath (w : List Bool) : (path w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [path,List.flatMap_cons,←path,List.length_append,ih,List.length_cons,Nat.mul_succ,
      show (signal b).length=4 by cases b <;> rfl,Nat.add_comm]

variable {α : Type} [DecidableEq α]

def depth (S : List α) := S.length.log2+1
def address (S : List α) (a : α) := bits (depth S) (S.idxOf a)
def lookup (S : List α) (f : Bool → α → Tape) : List Bool → Tape
  | [] => []
  | q::v => match S[value v]? with
    | none => []
    | some a => f q a

def directory (S : List α) (f : Bool → α → Tape) := tree (depth S+1) (lookup S f)

theorem index {a : α} {S : List α} (h : a∈S) : S[S.idxOf a]?=some a := by
  induction S with
  | nil => contradiction
  | cons b S ih =>
    by_cases e : b=a
    · subst b;rw [List.idxOf_cons_self];rfl
    have d := (List.mem_cons.mp h).resolve_left (Ne.symm e)
    simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq,e,↓reduceIte,List.getElem?_cons_succ]
    exact ih d

theorem chosen (S : List α) (f : Bool → α → Tape) (q : Bool) (a : α) (h : a∈S) :
    lookup S f (q::address S a)=f q a := by
  have l : S.idxOf a<2^depth S := Nat.lt_trans (List.idxOf_lt_length h) Nat.lt_log2_self
  rw [lookup,address,bits.exact _ _ l,index h]

def query (S : List α) (q : Bool) (a : α) := signal q++path (address S a)

theorem read (P : Tape) (S : List α) (f : Bool → α → Tape)
    (q : Bool) (a : α) (h : a∈S) :
    Maps P (query S q a) (query S q a) (directory S f) (f q a) := by
  have y := branch P (q::address S a) (lookup S f)
  rw [List.length_cons,chosen S f q a h] at y
  rw [show (address S a).length=depth S from bits.size _ _] at y
  exact y

end Rule30.Penta
