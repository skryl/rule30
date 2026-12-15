import Rule30.TwoColumnRegionComplete

/-! Build each reachable set and each key once. Cache the final
assignment for the local tests on restricted tables. -/
namespace Rule30.Two.Column.Path.Region.Graph
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {q i j k : Label m} {n : Nat}

def lookup {α : Type} (a : Array α) (e : a.size=m+1) (i : Label m) :=
  a[i.val]'(by rw [e];exact i.isLt)

theorem cached {α : Type} (f : Label m → α) :
    lookup (Array.ofFn f) Array.size_ofFn=f := by
  funext i
  simp [lookup]

def keys (p : Table m) (u : Label m → List (Label m)) (i : Label m) :=
  let same := fun j => (u i).contains j && (u j).contains i
  let first := ((Paths.labels m).find? same).getD i
  if decide (p i≠.halt) && (u i).any (fun j => decide (p j=.halt)) then
    (u i).length*(m+1)+first.val+1 else 0

def weights (k : Label m → Nat) (i : Label m) :=
  ((Paths.labels m).filter (fun j => decide (k j<k i))).length

def assign (p : Table m) :=
  let u := Array.ofFn (forward p)
  let k := Array.ofFn (keys p (lookup u Array.size_ofFn))
  Array.ofFn (weights (lookup k Array.size_ofFn))

def fast (p : Table m) := lookup (assign p) Array.size_ofFn

theorem fast_eq (p : Table m) : fast p=rank p := by
  simp only [fast,assign,cached];rfl

def recognize (p : Table m) := check p (fast p)

theorem recognizes : recognize p=true ↔ ∃ r, Plan p r := by
  rw [recognize,fast_eq]
  exact exact_test

theorem run (h : recognize p=true) (s : State m) :
    (Sheet.simulation p).Rel s (row p (fast p) (fun _ => false) s (Path.capacity s)) :=
  accepted h (fits s) _

end Rule30.Two.Column.Path.Region.Graph
