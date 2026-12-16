import Rule30.MovingReelSpoolPin

/-!
Keep the even frames and ignore empty symbols. The streaming
reader needs a fixed clock and one frame at a time.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin.Track (Alphabet)

variable {α : Type}

def select : Bool → Frames α → List α
  | _,[] => []
  | b,x::w => (if b then [] else x.toList) ++ select (!b) w

def gather (f : Nat → Option α) : Bool → Nat → Nat → List α
  | _,_,0 => []
  | b,i,n+1 => (if b then [] else (f i).toList) ++ gather f (!b) (i+1) n

def stream (a : Alphabet α) (z : Row) (n : Nat) := gather (read a z) false 0 n

variable {n i : Nat} {w : Frames α}

theorem gathers {f : Nat → Option α} (b : Bool)
    (p : ∀j,f (i+j)=w[j]?.join) (l : w.length≤n) :
    gather f b i n=select b w := by
  induction n generalizing i b w with
  | zero =>
    rw [show w=[] from List.eq_nil_of_length_eq_zero (by omega)];rfl
  | succ n ih =>
    cases w with
    | nil =>
      have h : f i=none := p 0
      have g : ∀j,f (i+1+j)=([] : Frames α)[j]?.join := by
        intro j;rw [show i+1+j=i+(j+1) by omega,p];rfl
      rw [gather,h,ih _ g (by simp)]
      cases b <;> rfl
    | cons x w =>
      have h : f i=x := p 0
      have g : ∀j,f (i+1+j)=w[j]?.join := by
        intro j;rw [show i+1+j=i+(j+1) by omega,p,List.getElem?_cons_succ]
      rw [gather,h,ih _ g (by simp at l;exact l),select]

theorem decoded (a : Alphabet α) (l : w.length≤n) :
    stream a (row a w) n=select false w :=
  gathers _ (fun j=>by rw [Nat.zero_add,readRow]) l

theorem clear (a : Alphabet α) (w : Frames α) (l : w.length≤i) :
    read a (row a w) i=none := by
  rw [readRow,List.getElem?_eq_none l];rfl

def archive : List α → Frames α
  | [] => [none,none]
  | x::v => none::some x::archive v

theorem archived (v : List α) (w : Frames α) :
    select false (archive v++w)=select false w := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    change select false (archive v++w)=_
    exact ih

theorem original (v : List α) (w : Frames α) (l : i≤v.length) :
    (archive v++w)[2*i+1]?.join=v[i]? := by
  induction v generalizing i with
  | nil => rw [show i=0 by simp at l;exact l];rfl
  | cons x v ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [archive,List.cons_append,List.cons_append,show 2*(i+1)+1=2*i+1+1+1 by omega,
        List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ]
      exact ih (by simp at l;exact l)

theorem recover (a : Alphabet α) (v : List α) (w : Frames α) (l : i≤v.length) :
    read a (row a (archive v++w)) (2*i+1)=v[i]? := by
  rw [readRow,original _ _ l]

theorem injective (a : Alphabet α) {v u : List α} {r s : Frames α}
    (h : row a (archive v++r)=row a (archive u++s)) : v=u := by
  have q (i : Nat) (l : i≤v.length) (m : i≤u.length) : v[i]?=u[i]? := by
    rw [←recover a v r l,←recover a u s m,h]
  have d : v.length=u.length := by
    by_cases t : v.length<u.length
    · have g := q v.length (by omega) (by omega)
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_getElem t] at g
      contradiction
    by_cases t : u.length<v.length
    · have g := q u.length (by omega) (by omega)
      rw [List.getElem?_eq_getElem t,List.getElem?_eq_none (by omega)] at g
      contradiction
    omega
  apply List.ext_getElem?
  intro i
  by_cases l : i≤v.length
  · exact q i l (by omega)
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Rule30.MovingReel.Spool
