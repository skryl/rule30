import Rule30.ForwardLoomLink

/-!
A finite list of arms for a westward packet. Each latch decides
whether to send a one or zero into the next. The terminal latch has
its arm set and inverts the final bit into the steering motor.
-/
namespace Rule30.ForwardLoom.Latch.Line
open Ruler (frame)
open Quick.Seven.Library.Steer
open Motor
open Landing (Armed head prelude)

abbrev Word := List Bool

def count (n : Nat) (u : Word) := ticks n*u.length
def pos (r : Int) (n : Nat) (u : Word) := r+↑(count n u)
def pin (r : Int) (n : Nat) (u : Word) := far (pos r n u) n+3
def arm (u : Word) := u.head?.getD true

def bed (r : Int) (n : Nat) : Word → Row
  | [] => prelude (idle r n) r (time n)
  | _::u => prepare (patch (bed r n u) (pos r n u) n (arm u) false (fun _ => false))
      (pos r n (false::u)) n

def line (r : Int) (n : Nat) (u : Word) (b : Bool) :=
  patch (bed r n u) (pos r n u) n (arm u) b (fun _ => false)

def Present (x : Row) (r : Int) (n : Nat) (u : Word) (b : Bool) :=
  ∀ i≤pin r n u, x i=line r n u b i

def evaluate : Word → Bool → Bool
  | [],b => !b
  | a::u,b => evaluate u (result a b)

variable {x : Row} {r : Int} {n : Nat} {u v : Word} {a b : Bool}

theorem count_cons (a : Bool) (u : Word) (n : Nat) :
    count n (a::u)=ticks n+count n u := by
  rw [count,List.length_cons,Nat.mul_succ,Nat.add_comm]
  rfl

theorem follow (r : Int) (n : Nat) (a : Bool) (u : Word) :
    pin r n u=pos r n (a::u)+↑(ticks n) := by
  rw [pin,span,pos,pos,count_cons]
  omega

theorem placed (r : Int) (n : Nat) (u : Word) (b : Bool) :
    Present (line r n u b) r n u b := fun _ _ => rfl

theorem Present.ready (h : Present x r n u b) :
    Ready x (pos r n u) n (arm u) b := by
  have l : Ready (line r n u b) (pos r n u) n (arm u) b := patched
  have e : pos r n u+7≤far (pos r n u) n := by unfold far;omega
  constructor
  · intro i hi
    rw [h _ (by unfold pin;omega)]
    exact l.low _ hi
  · intro i lo hi
    rw [h _ (by unfold pin;omega)]
    exact l.gap i lo hi
  intro i hi
  rw [h _ (by unfold pin;omega)]
  exact l.high _ hi

theorem Present.low (h : Present x r n u b) :
    ∀ i≤pos r n u, x i=bed r n u i := by
  intro i hi
  rw [h _ (by unfold pin far;omega)]
  exact patch_low _ _ _ _ _ _ i hi

theorem Present.data (h : Present x r n u b) :
    x (pos r n u+6)=arm u ∧ x (pin r n u)=b := h.ready.bits

theorem different (r : Int) (n : Nat) (u : Word) (b c : Bool) (i : Int) (e : i≠pin r n u) :
    line r n u b i=line r n u c i := by
  unfold pin at e
  simp [line,patch,if_neg e]

theorem Present.set (h : Present x r n u b) (y : Row)
    (same : ∀ i<pin r n u, y i=x i) :
    Present y r n u (y (pin r n u)) := by
  intro i lo
  by_cases e : i=pin r n u
  · rw [e]
    exact (placed r n u _).data.2.symm
  rw [same _ (by omega),h _ lo,different _ _ _ _ (y (pin r n u)) _ e]

/-- The old target is one. The new value is literally the data bit of
the following stage, regardless of the old upper continuation. -/
theorem Present.pass (h : Present x r n (a::u) b) :
    frame x (time n) (pos r n (a::u))=true ∧
    run x (ticks n) (pin r n u)=result a b ∧
    Present (run x (ticks n)) r n u (result a b) := by
  have l : ∀ i≤pos r n (a::u), x i=prepare (line r n u false) (pos r n (a::u)) n i :=
    h.low
  obtain ⟨z,f,d⟩ := h.ready.link l
  rw [←follow] at z d
  change run x (ticks n) (pin r n u)=result a b at d
  refine ⟨f,d,?_⟩
  have q := (placed r n u false).set (run x (ticks n)) z
  rwa [d] at q

theorem Present.arrival (h : Present x r n u b) :
    Armed (run x (count n u+ticks n)) (head r (time n)) (evaluate u b) := by
  induction u generalizing x b with
  | nil =>
    have e : pos r n []=r := by simp [pos,count]
    have l := h.low
    have d := h.ready.drive
    rw [e,bed] at l
    rw [e] at d
    rw [show count n []=0 by simp [count],Nat.zero_add,evaluate]
    exact Landing.armed l d
  | cons a u ih =>
    rw [count_cons,Nat.add_assoc,run_add,evaluate]
    exact ih h.pass.2.2

def fold (u : Word) (b : Bool) := u.foldl (fun c a => result a c) b

theorem Present.suffix (h : Present x r n (v++u) b) :
    Present (run x (count n v)) r n u (fold v b) := by
  induction v generalizing x b with
  | nil => simpa [fold,count,run] using h
  | cons a v ih =>
    rw [List.cons_append] at h
    rw [count_cons,run_add]
    exact ih h.pass.2.2

/-- Every intermediate payload is readable on the very same path going
west at unit speed. No timing information is needed to run the latches. -/
theorem Present.trace (h : Present x r n (v++u) b) :
    run x (count n v) (pin r n (v++u)-↑(count n v))=fold v b := by
  have e : pin r n (v++u)-↑(count n v)=pin r n u := by
    rw [pin,pin,span,span,pos,pos,count,count,count,List.length_append,Nat.mul_add]
    omega
  rw [e]
  exact h.suffix.data.2

end Rule30.ForwardLoom.Latch.Line
