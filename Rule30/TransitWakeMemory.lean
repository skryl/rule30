import Rule30.TransitWakeArray
import Rule30.TransitPostCode

/-!
A coherent infinite register. For digit i one can calibrate the
eventual signal separately, using a whole number of its periods.
The resulting ideal tape agrees with the actual raw tape on every
fixed finite prefix once that prefix has settled. Each observation
uses one ordinary left-going cell for each bit.
-/
namespace Rule30.Transit.Wake
open Carrier (ray)
open Center (Edge)
open Ruler.Tapped.Flow (Bits Digital)
open Arithmetic (Agree Tape)

def book (x : Row) (a : Int) : Bits :=
  fun t i => ray x (2*cost (2^i)+t) (tap x a i)

def raw (x : Row) (a : Int) : Bits := fun t i => ray x t (tap x a i)

variable {x : Row} {a : Int} {t i m : Nat}

theorem at_tap (e : Edge x a) {j : Int} (h : Rail (ray x t) (2^i) j) :
    j=tap x a i := by
  have g := h.later (cost (2^i))
  have r := (ready e i).later t
  rw [← Carrier.add] at g r
  rw [Nat.add_comm] at g
  exact g.unique r

/-- A finite check that can be used in place of the large general
search bound. The first disagreement has survived an entire period. -/
theorem certificate (e : Edge x a) {j : Int}
    (before : Closed (ray x t) (2^i) (j-1))
    (last : ray x (t+2^i+2^i) j≠ray x (t+2^i) j) :
    j=tap x a i ∧ Rail (ray x t) (2^i) j := by
  have h : Rail (ray x t) (2^i) j := by
    apply resolve before (Nat.two_pow_pos _)
    intro eq
    rw [Carrier.add,Carrier.add] at last
    exact last (eq _ (Int.le_refl _))
  exact ⟨at_tap e h,h⟩

theorem digital (e : Edge x a) : Digital (book x a) := by
  intro i t
  have h : Rail (ray x (2*cost (2^i))) (2^i) (tap x a i) :=
    ready_after e (by omega)
  rw [book,book,Carrier.add,h.flip,← Carrier.add]

theorem actual (e : Edge x a) (le : cost (2^i)≤t) : book x a t i=raw x a t i := by
  have g := (ready_after e le).double.multiple (bound (2^i)+1)
  rw [Nat.mul_right_comm,Nat.mul_comm _ 2] at g
  rw [book,Nat.add_comm,Carrier.add]
  exact g _ (Int.le_refl _)

theorem cost.mono (le : i≤m) : cost (2^i)≤cost (2^m) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) le
  exact Nat.mul_le_mul h (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add h h)) 1)

theorem settled (e : Edge x a) (le : cost (2^m)≤t) :
    Agree m (book x a t) (raw x a t) :=
  fun _ l => actual e (Nat.le_trans (cost.mono (Nat.le_of_lt l)) le)

theorem update (e : Edge x a) (le : cost (2^m)≤t) :
    Agree m (Lag.advance (book x a) (raw x a t)) (raw x a (t+1)) := by
  have q := (Lag.advance.unit (book x a)).preserve (settled e le)
  rw [Lag.advance.follows (digital e)] at q
  exact fun j l => (q j l).symm.trans (settled e (t:=t+1) (by omega) j l)

theorem late (n k start : Nat) :
    start≤k+2^n*start := by
  have g := Nat.mul_le_mul_right start (Nat.two_pow_pos n)
  omega

theorem full (e : Edge x a) (m start : Nat) (w : Tape) :
    ∃ t, start≤t ∧ ∀ k, Agree m (raw x a (t+2^m*k)) w := by
  obtain ⟨t,_,eq⟩ := Lag.assign (digital e) m w
  let n := max start (cost (2^m))
  have l := late m t n
  refine ⟨t+2^m*n,by unfold n at *;omega,fun k j u => ?_⟩
  have r := eq (n+k) j u
  rw [Nat.mul_add,← Nat.add_assoc] at r
  exact (settled e (m:=m) (t:=t+2^m*n+2^m*k) (by unfold n at *;omega) _ u).symm.trans r

end Rule30.Transit.Wake
