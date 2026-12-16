import Rule30.MovingReelSpoolTwin

/-!
A fixed one-in-four reader. A pair of blank frames flips one
coordinate of the reader while leaving the other unchanged.
-/
namespace Rule30.MovingReel.Spindle
open DoubleRelay.Bobbin.Track (Alphabet)
open Spool (Frames alphabet read row readRow)

variable {α : Type}

def select : Bool → Bool → Frames α → List α
  | _,_,[] => []
  | p,b,x::w =>
    (if p || b then [] else x.toList) ++ select (p ^^ b) (!b) w

def gather (f : Nat → Option α) : Bool → Bool → Nat → Nat → List α
  | _,_,_,0 => []
  | p,b,i,n+1 =>
    (if p || b then [] else (f i).toList) ++ gather f (p ^^ b) (!b) (i+1) n

def output (a : Alphabet α) (z : Row) (n : Nat) :=
  gather (read (alphabet a) z) false false 0 n

def finish (w : Frames α) : Frames (Option α) :=
  w.map (Option.map some)++[some none,some none,some none,some none]

def lead : List α → Frames α
  | [] => [none,none,none,none]
  | x::u => none::some x::none::none::lead u

def install (a : Alphabet α) (u : List α) (w : Frames α) :=
  row (alphabet a) (finish (lead u++w))

variable {n i : Nat} {w : Frames α}

theorem gathers {f : Nat → Option α} (p b : Bool)
    (h : ∀j,f (i+j)=w[j]?.join) (l : w.length≤n) :
    gather f p b i n=select p b w := by
  induction n generalizing i p b w with
  | zero =>
    rw [show w=[] from List.eq_nil_of_length_eq_zero (by omega)];rfl
  | succ n ih =>
    cases w with
    | nil =>
      have a : f i=none := h 0
      have g : ∀j,f (i+1+j)=([] : Frames α)[j]?.join := by
        intro j;rw [show i+1+j=i+(j+1) by omega,h];rfl
      rw [gather,a,ih _ _ g (by simp)]
      cases p <;> cases b <;> rfl
    | cons x w =>
      have a : f i=x := h 0
      have g : ∀j,f (i+1+j)=w[j]?.join := by
        intro j;rw [show i+1+j=i+(j+1) by omega,h,List.getElem?_cons_succ]
      rw [gather,a,ih _ _ g (by simp at l;exact l),select]

theorem terminal (w : Frames α) (p b : Bool) :
    select p b (finish w)=(select p b w).map some++[none] := by
  induction w generalizing p b with
  | nil => cases p <;> cases b <;> rfl
  | cons x w ih =>
    rw [finish,List.map_cons,List.cons_append,←finish,select,select,ih]
    cases x <;> cases p <;> cases b <;> rfl

theorem archive (v : List α) (w : Frames α) :
    select false false (lead v++w)=select false false w := by
  induction v with
  | nil => rfl
  | cons x v ih => exact ih

theorem enough (a : Alphabet α) (v : List α) (w : Frames α)
    (l : (finish (lead v++w)).length≤n) :
    output a (install a v w) n=(select false false w).map some++[none] := by
  rw [output,install,gathers _ _ (fun j=>by rw [Nat.zero_add,readRow]) l,terminal,archive]

theorem arity (v : List α) : (lead v).length=4*v.length+4 := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [lead,ih];omega

theorem original (v : List α) (w : Frames α) (l : i≤v.length) :
    (lead v++w)[4*i+1]?.join=v[i]? := by
  induction v generalizing i with
  | nil => rw [show i=0 by simp at l;exact l];rfl
  | cons x v ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [lead,List.cons_append,List.cons_append,List.cons_append,List.cons_append,
        show 4*(i+1)+1=4*i+1+1+1+1+1 by omega]
      simp only [List.getElem?_cons_succ]
      exact ih (by simp at l;exact l)

theorem old (a : Alphabet α) (v : List α) (w : Frames α) (p : i≤v.length) :
    read (alphabet a) (install a v w) (4*i+1)=(v[i]?).map some := by
  have l : 4*i+1<((lead v++w).map (Option.map some)).length := by
    rw [List.length_map,List.length_append,arity];omega
  rw [install,readRow,finish,List.getElem?_append_left l,List.getElem?_map,←original v w p]
  cases (lead v++w)[4*i+1]? with
  | none => rfl
  | some x => cases x <;> rfl

end Rule30.MovingReel.Spindle
