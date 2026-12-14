import Rule30.TransitIntegrals
import Rule30.TransitDegree
import Rule30.TransitFrontRays

/-!
Read the binary differences of a live source at a single deadline.
Comparing all settings of every other receiver bit integrates the
source in time. At a dyadic deadline, integration cancels a derivative
of the same order. The remaining derivatives are taken in the initial
phase of the source, with no shift of the observation time.
-/
namespace Rule30.Transit.Sense
open Arithmetic
open Time (Line change)
open Ruler (frame)

/-- The source is the ray at coordinate a in the moving frame. -/
def signal (x : Row) (a : Int) : Line := fun t => frame x t a

/-- XOR over the 2^d settings of the odd receiver sites. This is an
identity between responses of different preparations. -/
def moment (x : Row) (a : Int) (y : Tape) (d : Nat) : Line :=
  fun t => Integrals.read 0 d (trace x a t) y

theorem lower (x : Row) (a : Int) (y : Tape) (d : Nat) :
    change (moment x a y (d+1)) = moment x a y d := by
  funext t
  simp only [change,moment,trace,Integrals.read_tick]
  exact (show ∀ u v : Bool, ((u ^^ v) ^^ u)=v by decide) _ _

theorem reduce (x : Row) (a : Int) (y : Tape) (d : Nat) :
    Time.diff (moment x a y d) d = moment x a y 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Time.diff_one,lower,ih]

theorem sample {x : Row} {a : Int} {y : Tape} (h : y 0=x a) :
    moment x a y 0 = Time.neg (signal x a) := by
  funext t
  have e : Agree 1 y (strip x a 0) := by
    intro i hi
    rw [show i=0 by omega,h]
    simp [strip,Cascade.frame,run]
  rw [moment,Integrals.read_zero,(packet _).preserve e 0 (by decide),physical]
  simp [Time.neg,signal,frame,strip,Cascade.frame]

theorem dyadic {x : Row} {a : Int} {y : Tape} {d j n : Nat} (h : y 0=x a)
    (pos : 0<d) (eq : d+j=2^n) :
    moment x a y d (2^n) = Time.diff (Time.neg (signal x a)) j 0 := by
  have z : moment x a y d 0=false := by
    cases d with
    | zero => contradiction
    | succ i => exact Integrals.read_nil _ _ _
  rw [← sample h,← reduce x a y d,← Time.diff_add,eq,Time.frobenius,z]
  simp

theorem phase (x : Row) (a : Int) (k j t : Nat) :
    Time.diff (Time.neg (signal (frame x k) a)) j t =
      Time.diff (Time.neg (signal x a)) j (k+t) := by
  induction j generalizing t with
  | zero => simp [Time.diff,Time.neg,signal,Ruler.add]
  | succ j ih => simp only [Time.diff,change,ih,Nat.add_assoc]

/-- Moment of depth 2^n-(j+1) is the j-th difference of the toggle
stream as a function of the starting phase k. -/
theorem derivative {x : Row} {a : Int} {y : Tape} {k d j n : Nat}
    (h : y 0=frame x k a) (pos : 0<d) (eq : d+(j+1)=2^n) :
    moment (frame x k) a y d (2^n) = Time.diff (change (signal x a)) j k := by
  rw [dyadic h pos eq,phase,Nat.add_zero k,Time.diff_one]
  have e : change (Time.neg (signal x a)) = change (signal x a) := by
    funext i
    exact (show ∀ u v : Bool, (!u ^^ !v)=(u ^^ v) by decide) _ _
  rw [e]

end Rule30.Transit.Sense
