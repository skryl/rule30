import Rule30.TransitLinkGate
import Rule30.TransitPostCode

/-!
Visit the same sparse rays at any fixed offset from each launch.
A unitriangular coordinate change on those raw cells transports the
whole register to that observation, with an inverse on every prefix.
In particular this works at the physical write and during its return.
-/
namespace Rule30.Transit.Link
open Ruler (frame)
open Arithmetic (Tape Agree Unitriangular)
open Ruler.Tapped.Flow (Bits Digital)
open Post (convert)

def memory (x : Row) (p : Nat) (r : Nat → Int) (i t : Nat) : Bits :=
  Front.sample x p r i t

variable {x : Row} {p i : Nat} {r : Nat → Int}

theorem memory.raw (x : Row) (p : Nat) (r : Nat → Int) (i t q k : Nat) :
    memory x p r i t q k=frame x (time p i q+t) (r (i+k)) := by
  rw [Nat.add_comm];rfl

theorem memory.zero (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :
    memory x p r i 0 q 0=source x p r i q := by
  rw [memory.raw,Nat.add_zero];rfl

theorem memory.one (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :
    memory x p r i 0 q 1=target x p r i q := by
  rw [memory.raw,Nat.add_zero];rfl

theorem memory.answer (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :
    memory x p r i (delay x p r i) q 1=result x p r i q := memory.raw ..

theorem Level.digital (h : Level x p r i) (t : Nat) :
    Digital (memory x p r i t) :=
  fun j q => h.rays.invert i t q j

theorem Level.full (h : Level x p r i) (t n : Nat) (w : Tape) :
    ∃ q, q<2^n ∧ ∀ d, Agree n (memory x p r i t (q+2^n*d)) w :=
  Lag.assign (h.digital t) n w

theorem Level.convert (h : Level x p r i) (t u : Nat) :
    let f := memory x p r i t
    let g := memory x p r i u
    Unitriangular (Post.convert f g) ∧
      (∀ q, Post.convert f g (f q)=g q) ∧
      (∀ w, Post.convert g f (Post.convert f g w)=w) :=
  ⟨Post.convert.unit (h.digital t) (h.digital u),Post.convert.spec (h.digital t) (h.digital u),
    Post.convert.undo (h.digital t) (h.digital u)⟩

theorem Level.recover (h : Level x p r i) (q t n : Nat) (w : Tape)
    (eq : Agree n w (memory x p r i t q)) :
    Agree n (Post.convert (memory x p r i t) (memory x p r i 0) w) (memory x p r i 0 q) := by
  have a := h.convert t 0
  have e := a.1.preserve eq
  rw [a.2.1 q] at e
  exact e

theorem Level.update (h : Level x p r i) (q : Nat) :
    Lag.advance (memory x p r i 0) (memory x p r i 0 q)=memory x p r i 0 (q+1) :=
  Lag.advance.follows (h.digital 0) _

/-- All four operational inputs coexist with every assignment of
any finite number of higher bits. No context search is needed. -/
theorem Level.cases (h : Level x p r i) (n : Nat) (w : Tape) (d v : Bool) :
    ∃ q, q<2^(n+2) ∧ ∀ b,
      let k := q+2^(n+2)*b
      source x p r i k=d ∧ target x p r i k=v ∧
      (∀ j, j<n → memory x p r i 0 k (j+2)=w j) ∧ result x p r i k=(v ^^ d) := by
  let u : Tape := fun j => if j=0 then d else if j=1 then v else w (j-2)
  obtain ⟨q,le,e⟩ := h.full 0 (n+2) u
  refine ⟨q,le,fun b => ?_⟩
  have first := e b 0 (by omega)
  have second := e b 1 (by omega)
  rw [memory.zero] at first
  rw [memory.one] at second
  refine ⟨first,second,fun j l => ?_,by rw [h.cnot,first,second];rfl⟩
  rw [e b (j+2) (by omega)]
  simp [u]

end Rule30.Transit.Link
