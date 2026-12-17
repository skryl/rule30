import Rule30.TraceShiftLatch

/-!
One literal control at the start or one restored bit just after
first contact suffices for the same implication. Every selected gate
which would preserve its target now toggles it. This is a statement
about the actual change at each destination, not an assumption that
the two old destinations still hold the same bit.
-/
namespace Rule30.TraceShift.Edge
open ClockPipeline (change)
open Counter (one tap)
open Ruler (frame)

abbrev Diagram := Nat → Row

/-- The physical center of the three inputs. -/
def center (k i : Nat) := address k (tap i)-1+↑(arrival k (tap i))

def toggle (x : Row) (j : Int) := x (j-1) ^^ step x j

def record (Y : Diagram) (k i : Nat) :=
  toggle (Y (arrival k (tap i))) (center k i)

def data (Y : Diagram) (k i : Nat) :=
  Y (arrival k (tap i)) (center k i+1)

def Diff (Y : Diagram) (k : Nat) (s : Int) :=
  ∀ t≥k+1, Rightmost (Y t) (run one t) (control k s+↑t)

def armed (k : Nat) (s : Int) := change one (control k s)
def rewind (k : Nat) (s : Int) : Diagram := fun t =>
  if t<k+1 then run one t else run (repair one k s) (t-(k+1))

theorem original (k : Nat) (s : Int) : Diff (run (armed k s)) k s := by
  intro t _
  apply Rightmost.after
  refine ⟨(ClockPipeline.isolated ..).mpr rfl,?_⟩
  intro i hi
  exact if_neg (by omega)

theorem intervention (k : Nat) (s : Int) : Diff (rewind k s) k s := by
  intro t h
  rw [rewind,if_neg (by omega)]
  exact carried _ _ _ _ h

theorem write (x : Row) (j : Int) : toggle x j=(x j || x (j+1)) := by
  rw [toggle,step,localRule]
  cases x (j-1) <;> cases x j <;> cases x (j+1) <;> rfl

variable {k i n : Nat} {s : Int} {Y : Diagram}

theorem old (hi : i<n) (h : Counter.start n≤k) :
    run one (arrival k (tap i)) (center k i)=false ∧
    data (run one) k i=before k i ∧ record (run one) k i=before k i := by
  have z : run one (arrival k (tap i)) (center k i)=false :=
    guard (Counter.clock i) (settled hi h)
  have w : data (run one) k i=before k i := by
    rw [data,center,show address k (tap i)-1+↑(arrival k (tap i))+1=
      address k (tap i)+↑(arrival k (tap i)) by omega]
    rfl
  exact ⟨z,w,by rw [record,write,z,Bool.false_or];exact w⟩

theorem late (k i : Nat) : k+1≤arrival k (tap i) := by
  have a : tap 0=3 := by decide
  have b : tap 0≤tap i := by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (Counter.increasing (by omega))
  unfold arrival age;omega

theorem guarded (g : Diff Y k s) (e : side (tap i)=s)
    (hi : i<n) (h : Counter.start n≤k) :
    data Y k i=before k i ∧ record Y k i=true := by
  have f := g _ (late k i)
  rw [show control k s+↑(arrival k (tap i))=center k i by
    rw [control,center,address,e]] at f
  have d := f.1
  rw [(old hi h).1] at d
  have b : Y (arrival k (tap i)) (center k i)=true := by simpa using d
  constructor
  · exact (f.2 _ (by omega)).trans (old hi h).2.1
  rw [record,write,b,Bool.true_or]

theorem force (g : Diff Y k 1) (hi : i<n) (h : Counter.start n≤k)
    (z : before k i=false) :
    record (run one) k i=false ∧ record Y k i=true := by
  refine ⟨(old hi h).2.2.trans z,?_⟩
  by_cases e : side (tap i)=1
  · exact (guarded g e hi h).2
  have w : side (tap i)=0 := by unfold side at *;omega
  have d := (g _ (late k i)).1
  rw [show control k 1+↑(arrival k (tap i))=center k i+1 by
    rw [control,center,address,w];omega] at d
  have a := (old hi h).2.1.trans z
  unfold data at a
  rw [a] at d
  have b : Y (arrival k (tap i)) (center k i+1)=true := by simpa using d
  rw [record,write,b,Bool.or_true]

end Rule30.TraceShift.Edge
