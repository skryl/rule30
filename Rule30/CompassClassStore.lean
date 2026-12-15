import Rule30.CompassClassFinite

/-!
Finite automata for an arbitrary fixed number of passes. Run
three successor automata in parallel, one for each hypothetical
ending phase. At the end choose the actual one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad

def Store : Nat → Type
  | 0 => Unit
  | k+1 => P × Bool × (P → Store k)

theorem bounded (k : Nat) : Bounded (Store k) := by
  induction k with
  | zero => exact trivialState
  | succ k ih => exact color.product (bit.product ih.thrice)

def summary (T : Table) : (k : Nat) → P → Word → Store k
  | 0, _, _ => ()
  | k+1, p, w =>
    (finish T p w,w.contains 2,fun q => summary T k q (out T p w))

def put (T : Table) : (k : Nat) → Store k → P → Store k
  | 0, _, _ => ()
  | k+1, (p,b,F), i =>
    (p+T.move i,b || (i==2),fun q => (child T p i).foldl (put T k) (F q))

def finish : (k : Nat) → Store k → Bool
  | 0, _ => false
  | k+1, (p,b,F) => b || finish k (F p)

theorem record (T : Table) (k : Nat) (p : P) (w u : Word) :
    u.foldl (put T k) (summary T k p w)=summary T k p (w++u) := by
  induction k generalizing p w u with
  | zero =>
    change (_ : Unit)=_
    exact Subsingleton.elim ..
  | succ k ih =>
    induction u generalizing w with
    | nil => simp
    | cons a u r =>
      have h : put T (k+1) (summary T (k+1) p w) a=summary T (k+1) p (w++[a]) := by
        have app : (w++[a]).contains (2:P)=(w.contains 2 || (a==2)) := by
          apply Bool.eq_iff_iff.mpr;simp [eq_comm (a:=(2:P))]
        simp only [summary,put,finishJoin,outJoin,Triad.finish,out,List.append_nil,ih,
          app]
      rw [List.foldl_cons,h,r,List.append_assoc,List.singleton_append]

theorem answer (T : Table) (n : Nat) (p : P) (w : Word) :
    finish (n+1) (summary T (n+1) p w)=ask T (p,w) n := by
  induction n generalizing p w with
  | zero => simp [summary,finish,ask]
  | succ n ih =>
    rw [summary,finish,ih,ask]
    rfl

abbrev Controller (n : Nat) := P × (P → Store (n+1))

def start (T : Table) (n : Nat) (p : P) : Controller n :=
  (p,fun q => summary T (n+1) q [])

def read (T : Table) (n : Nat) (s : Controller n) (b : Bool) : Controller n :=
  (s.1+1,fun q => if b then put T (n+1) (s.2 q) s.1 else s.2 q)

def done (n : Nat) (s : Controller n) := finish (n+1) (s.2 s.1)

theorem prefixRead (T : Table) (n : Nat) (p : P) (w : List Bool) (u : Word) :
    w.foldl (read T n) (p,fun q => summary T (n+1) q u)=
      ((encode p w).1,fun q => summary T (n+1) q (u++(encode p w).2)) := by
  induction w generalizing p u with
  | nil => simp [encode]
  | cons b w ih =>
    cases b with
    | false =>
      rw [List.foldl_cons,read]
      exact ih _ _
    | true =>
      have f : read T n (p,fun q => summary T (n+1) q u) true=
          (p+1,fun q => summary T (n+1) q (u++[p])) := by
        refine Prod.ext rfl ?_
        funext q
        exact record T (n+1) q u [p]
      rw [List.foldl_cons,f,ih,List.append_assoc,List.singleton_append]
      rfl

theorem entered (T : Table) (n : Nat) (p : P) (w : List Bool) :
    done n (w.foldl (read T n) (start T n p))=ask T (encode p w) n := by
  rw [start,prefixRead,done]
  exact answer T n _ _

end Rule30.Rotor.Front.Pair.Compass.Class
