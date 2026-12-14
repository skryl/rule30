import Rule30.TransitWestProgram

/-!
Capture a live source bit. The first differing visible symbol can
always be sampled, even when only the OR differs. Deliver that bit
to an independently specified list of Boolean updates, then hold
the result on a left-going carrier. No action is taken after launch.
-/
namespace Rule30.Transit.West
open Carrier (ray Agree)
open Commands (Op Tail)
open Ruler (frame)

/-- Use cell d or d+1, respectively. The second is visible when d is low. -/
def read (x : Row) (d : Int) (n : Nat) (far : Bool) :=
  frame x n (if far then d+1 else d)

def Admitted (x : Row) (d : Int) (n : Nat) (far : Bool) :=
  far=true → frame x n d=false

/-- Align the sampled bit with left-going coordinate r at tick n. -/
def address (r : Int) (n : Nat) (far : Bool) : Int :=
  r-2*n-(if far then 1 else 0)

def load (x : Row) (d r : Int) (n : Nat) (far : Bool) (goal data : Row) :=
  prepare x d (address r n far) n goal data

variable {x y data goal : Row} {d r : Int} {n : Nat} {far : Bool}

theorem loading (h : Common x data d n) (ok : Admitted data d n far)
    (zero : goal (r-1)=false) :
    let z := load x d r n far goal data
    Agree (r-1) (ray z n) goal ∧ ray z n r=read data d n far := by
  let a := address r n far
  let z := load x d r n far goal data
  have prior : Agree (a+2*n-1) (ray z n) goal := reach h a _
  have src : Supplies z a data d := supplies a _ data d
  have low := src.site n 0 (by decide)
  simp only [Int.add_zero] at low
  have high := src.site n 1 (by decide)
  cases far with
  | false =>
    have eq : a+2*n=r := by unfold a address; simp <;> omega
    rw [eq] at low prior
    exact ⟨prior,low⟩
  | true =>
    have eq : a+2*n=r-1 := by unfold a address; simp <;> omega
    rw [eq] at low prior high
    rw [Int.sub_add_cancel] at high
    refine ⟨?_,high⟩
    intro j hj
    by_cases last : j=r-1
    · rw [last,zero]
      exact low.trans (ok rfl)
    exact prior _ (by omega)

theorem choice (e : trace x d n ≠ trace y d n) :
    ∃ far, Admitted x d n far ∧ Admitted y d n far ∧ read x d n far ≠ read y d n far := by
  by_cases f : frame x n d=frame y n d
  · refine ⟨true,?_⟩
    simp only [trace,visible,pair,f] at e
    cases h : frame y n d <;> simp [h] at e
    exact ⟨fun _ => f.trans h,fun _ => h,e⟩
  exact ⟨false,by simp [Admitted],by simp [Admitted],f⟩

/-- The first instruction optionally complements the sample. -/
def code (n : Nat) (invert : Bool) (ops : List Op) :=
  Commands.program ((invert,false)::ops) n

def receiver (x : Row) (d : Int) (n : Nat) (far invert : Bool) (ops : List Op) :=
  load x d 1 n far (code n invert ops)

def budget (n : Nat) (ops : List Op) := 28*(2*n+ops.length+1)

variable {invert : Bool} {ops : List Op}

theorem code_zero (n : Nat) (invert : Bool) (ops : List Op) :
    code n invert ops 0=false := by
  simp [code,Commands.program,Commands.undo,Commands.back]

theorem left_background (j : Int) (lo : j≤-(↑(budget n ops):Int)) :
    receiver x d n far invert ops data j=Carrier.background j := by
  have tail : Tail (code n invert ops) (n+ops.length+1) n := by
    intro k hk
    exact Commands.tail ((invert,false)::ops) n k (by simp only [List.length_cons];omega)
  apply left tail
  · unfold address
    split <;> omega
  unfold budget at lo
  omega

theorem fixed (j : Int) (lo : j<address 1 n far) :
    receiver x d n far invert ops data j=receiver x d n far invert ops y j := by
  simp [receiver,load,prepare,attach,lo]

theorem source (t : Nat) :
    Supplies (frame (receiver x d n far invert ops data) t) (address 1 n far)
      (frame data t) d :=
  (supplies _ _ _ _).after t

theorem arrives (h : Common x data d n) (ok : Admitted data d n far) :
    let z := receiver x d n far invert ops data
    Agree 0 (ray z n) (code n invert ops) ∧ ray z n 1=read data d n far :=
  loading h ok (r:=1) (code_zero n invert ops)

/-- Any list of single-bit commands can process the actual sample. The
literal result then remains readable at every fourth tick. -/
theorem execute (h : Common x data d n) (ok : Admitted data d n far) (k : Nat) :
    ray (receiver x d n far invert ops data) (n+1+ops.length+4*k) 1 =
      Commands.execute ops (invert ^^ read data d n far) := by
  obtain ⟨low,bit⟩ := arrives (invert:=invert) (ops:=ops) h ok
  have hit := Commands.result ((invert,false)::ops) (t:=n) low k
  rw [List.length_cons,← Carrier.add,show n+(ops.length+1+4*k)=n+1+ops.length+4*k by omega,
    bit] at hit
  simpa [Commands.execute,Commands.act,localRule] using hit

end Rule30.Transit.West
