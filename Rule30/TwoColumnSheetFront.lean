import Rule30.TwoColumnSheetPrefix

/-! Traverse the prefix lists once, collecting all jobs in order. -/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

variable (p : Table m) (free : Mask m) (q : Label m) (b : Nat)

def initial := ([[]] : List (Path m)).filter (viable p free q b)

def next (L : List (Path m)) :=
  ((Pool.extend L).filter (viable p free q b)).filter (Pool.feasible q)

def select (L : List (Path m)) :=
  ((L.filter (First.eligible q)).filter (allowed q b)).filter (allow p free q)

def front : Nat → List (Path m)
  | 0 => initial p free q b
  | i+1 => next p free q b (front i)

theorem pool (i : Nat) : front p free q b i=(Pool.pool q i).filter (viable p free q b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [front,ih,next,extend,Pool.pool,List.filter_filter,List.filter_filter]
    congr 1
    funext w
    exact Bool.and_comm _ _

theorem selected (i : Nat) : select p free q b (front p free q b i)=jobs p free q b i := by
  rw [pool]
  simp only [select,jobs,batch,First.batch,List.filter_filter]
  congr 1
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨g,l,u,_⟩ => ⟨g,l,u⟩,fun ⟨g,l,u⟩ => ⟨g,l,u,needed u l g⟩⟩

def collect : Nat → List (Path m) → List (List (Path m))
  | 0,_ => []
  | n+1,L => select p free q b L :: collect n (next p free q b L)

def compile (n : Nat) := collect p free q b n (initial p free q b)

theorem get (i n k : Nat) (e : k<n) :
    (collect p free q b n (front p free q b i))[k]?=some (jobs p free q b (i+k)) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [collect,selected]
    | succ k =>
      rw [collect,List.getElem?_cons_succ,←front,ih (i+1) k (by omega),Nat.add_right_comm,Nat.add_assoc]

theorem entry (n k : Nat) (e : k<n) :
    (compile p free q b n)[k]?=some (jobs p free q b k) := by
  simpa only [compile,front,Nat.zero_add] using get p free q b 0 n k e

theorem size (n : Nat) : (compile p free q b n).length=n := by
  suffices ∀ (L : List (Path m)), (collect p free q b n L).length=n from this _
  induction n with
  | zero => intro _;rfl
  | succ n ih => intro L;rw [collect,List.length_cons,ih]

end Rule30.Two.Column.Path.Sheet
