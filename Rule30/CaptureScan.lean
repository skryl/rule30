import Rule30.CaptureStation
import Rule30.CapturePair

/-!
On an installed Rule 30 row, each round generates a new pair.
A later change in one physical tap compares the pair with the query.
This tap drives an eight-cell stationary detector after a fixed number
of rounds. The generator itself is undisturbed and continues running.
-/
namespace Rule30.Capture.Scan
open Ruler Ruler.Tapped Ruler.Tapped.Flow
open TritLatch (pulse)

def interval (n : Nat) := period n*35
def boundary (n : Nat) := address (n+1)
def inputRow (k n s : Nat) := shift (round (phase k) n s) (boundary n)
def sample (x : Row) (n h m : Nat) :=
  shift (frame x (interval n*m)) (axis h true-boundary n)

def digits (decisions : Bool) (x : Row) (n i : Nat) :=
  if decisions then outputs x (2*n+i) else input x (2*n+i)

def generated (mode : Bool) (k n m i : Nat) :=
  digits mode (round (phase k) n m) n i

theorem digital (mode : Bool) (k n : Nat) : Digital (generated mode k n) := by
  cases mode
  · exact changing k n
  exact rolling k n

theorem preserved (k n s h m : Nat) :
    ∀ i≥boundary n,
      sample (install (inputRow k n s) h true) n h m i=round (phase k) n (s+m) i := by
  intro i hi
  rw [sample,shift,frame,show axis h true-boundary n+i+↑(interval n*m)=
    axis h true+↑(interval n*m)+(i-boundary n) by omega,
    source _ _ _ _ _ (by omega),inputRow,moving,shift,
    show boundary n+(i-boundary n)=i by omega,round,←add,round,interval,Nat.mul_assoc,
    Nat.mul_add 35,Nat.mul_add (period n)]

theorem physical (k n s m : Nat) :
    frame (inputRow k n s) (interval n*m) 0=stored (phase k) n (s+m) 2 := by
  rw [inputRow,moving,shift,Int.add_zero,round,←add,stored,input,round,interval,
    Nat.mul_assoc,Nat.mul_add 35,Nat.mul_add (period n),boundary,address,Nat.mul_succ]

theorem shared {x y : Row} {n : Nat} (same : ∀ i≥boundary n, x i=y i) :
    ∀ j≤n, arrival x j=arrival y j ∧ issue x j=issue y j := by
  have seen (j : Nat) (lt : j≤n) (t : Nat) :
      inspect (frame x t) j=inspect (frame y t) j := by
    apply (same_step _).1
    intro i hi
    apply Ruler.same same
    by_cases e : j=n
    · rw [e] at hi;exact hi
    have a : boundary n<address (j+1) :=
      Tapped.order ruler (a:=2*(j+1)) (b:=2*(n+1)) (by omega)
    omega
  intro j le
  have when : arrival x j=arrival y j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [arrival,arrival,ih (by omega),duration,duration,seen j (by omega)]
  rw [when,issue,issue,state,state,when,seen j le]
  exact ⟨rfl,rfl⟩

theorem raw_digits {x y : Row} {n : Nat} (same : ∀ i≥boundary n, x i=y i)
    (mode : Bool) {i : Nat} (lt : i<2) :
    digits mode x n i=digits mode y n i := by
  cases mode
  · exact same _ (Int.le_of_lt (Tapped.order ruler (a:=2*n+i) (b:=2*(n+1)) (by omega)))
  change outputs x (2*n+i)=outputs y (2*n+i)
  have e := (shared same n (by omega)).2
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [Nat.add_zero,act,act,e]
  rw [wait_bit,wait_bit,e]

structure Query where
  mode : Bool
  k : Nat
  width : Nat
  a : Bool
  b : Bool
  offset : Nat
  count : Nat
  loops : Nat

namespace Query
variable (z : Query)

def candidates := generated z.mode z.k z.width
def raw := stored (phase z.k) z.width
def start := Pair.load z.candidates z.raw z.a z.b z.offset z.count
def lag := Pair.lag z.candidates z.raw z.a z.b
def horizon := interval z.width*(z.lag+z.count+8*z.loops)
def stream := inputRow z.k z.width z.start
def row := install z.stream z.horizon true
def reading (m : Nat) := sample z.row z.width z.horizon m
def read (m i : Nat) := digits z.mode (z.reading m) z.width i
def register (m : Nat) := z.reading m (boundary z.width)
def reports := time z.horizon true

theorem live (m : Nat) :
    ∀ i≥boundary z.width, z.reading m i=round (phase z.k) z.width (z.start+m) i :=
  preserved _ _ _ _ _

theorem real (m : Nat) {i : Nat} (lt : i<2) :
    z.read m i=z.candidates (z.offset+m) i :=
  (raw_digits (z.live m) z.mode lt).trans
    (Pair.unchanged _ _ _ _ (digital z.mode z.k z.width) z.offset z.count m i lt)

theorem value (m : Nat) : z.register m=z.raw (z.start+m) 2 := by
  rw [register,z.live m _ (Int.le_refl _),raw,stored,input,boundary,address,Nat.mul_succ]

theorem generated_pair (m r : Nat) :
    (z.read m 0=z.read r 0 ∧ z.read m 1=z.read r 1) ↔ m%4=r%4 := by
  have p := (digital z.mode z.k z.width).prefix_mod (z.offset+m) (z.offset+r) 2
  rw [z.real _ (by decide : 0<2),z.real _ (by decide : 0<2),
    z.real _ (by decide : 1<2),z.real _ (by decide : 1<2)]
  rw [show 2^2=4 by decide] at p
  rw [show (m%4=r%4)=((z.offset+m)%4=(z.offset+r)%4) by apply propext;omega,←p]
  constructor
  · intro h i lt
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact h.1
    exact h.2
  exact fun h => ⟨h 0 (by decide),h 1 (by decide)⟩

theorem same_raw (m : Nat) {i : Nat} (lt : i<2) :
    z.read m i=z.candidates (z.start+m) i := raw_digits (z.live m) _ lt

/-- The physical change of the register equals the pattern comparison,
up to one fixed polarity, on every round forever. -/
theorem compare (m : Nat) :
    (z.register (m+z.lag) ^^ z.register (m+z.lag+1)) =
      (Pair.bias z.raw ^^ decide (z.read m 0=z.a ∧ z.read m 1=z.b)) := by
  rw [z.value,z.value,z.same_raw _ (by decide : 0<2),z.same_raw _ (by decide : 1<2),
    ← Nat.add_assoc z.start (m+z.lag),← Nat.add_assoc z.start m]
  exact Pair.gate z.candidates z.raw z.a z.b (digital _ _ _) (changing _ _) (z.start+m)

theorem held : frame z.stream z.horizon 0=z.register (z.lag+z.count) := by
  rw [z.value,stream,horizon,physical,raw,← Nat.add_assoc]
  exact (changing z.k z.width).stable (by decide : 2<3) _ _

theorem collected (le : z.count≤4) :
    frame z.stream z.horizon 0=true ↔ Pair.Found z.read z.a z.b 0 z.count := by
  rw [z.held,z.value,← Nat.add_assoc]
  have p := Pair.detector z.candidates z.raw z.a z.b (digital _ _ _) (changing _ _)
    z.offset z.count le
  have e : Pair.Found z.read z.a z.b 0 z.count ↔
      Pair.Found z.candidates z.a z.b z.offset z.count := by
    simp only [Pair.Found,Pair.Hit,Nat.zero_add,z.real _ (by decide : 0<2),
      z.real _ (by decide : 1<2)]
  rw [e]
  exact p

/-- The same eight stationary cells report the bounded search and
are silent at every tick on a negative result. -/
theorem capture (le : z.count≤4) (t : Nat) :
    pulse.fires (run z.row t) ↔
      z.reports≤t ∧ (t-z.reports)%17=0 ∧
      ∃ m<z.count, z.read m 0=z.a ∧ z.read m 1=z.b := by
  rw [row,fires,z.collected le]
  simp only [Pair.Found,Pair.Hit,Nat.zero_add,reports]

theorem eventually (le : z.count≤4) :
    pulse.eventually z.row ↔ ∃ m<z.count, z.read m 0=z.a ∧ z.read m 1=z.b := by
  rw [row,eventual,z.collected le]
  simp only [Pair.Found,Pair.Hit,Nat.zero_add]

end Query
end Rule30.Capture.Scan
