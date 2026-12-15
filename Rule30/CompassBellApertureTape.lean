import Rule30.CompassBellApertureRun
import Rule30.CompassArchive

/-!
With a blank right tail the full tape can be represented by a
natural number. A restored pass adds T sites at the bottom, applies
G exactly T times and preserves the whole previous word injectively.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
open Port.Wake.Archive (restore restore_eq top_run)
open Watched (pack pack_bit Top)
open Plan.Packed (join join_left join_right)

def literal (x : Nat) : Tape := x.testBit

def control (T : Nat) := pack (List.ofFn fun i : Fin T => wall T 0 (T-1-i.val))

def enter (T x : Nat) := join 1 T (control T) x

def next (T x : Nat) := evolve (enter T x) T

def tape (T x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => next T (tape T x n)

def previous (T y : Nat) := restore T y >>> T

theorem control_bit (T : Nat) {i : Nat} (h : i<T) :
    (control T).testBit i=wall T 0 (T-1-i) := by
  unfold control
  rw [pack_bit,List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn]
  rfl

theorem entered (T x : Nat) : prepare T (literal x)=literal (enter T x) := by
  funext i
  rw [prepared]
  unfold literal enter
  split
  · rename_i h
    rw [←control_bit T h]
    simpa [Plan.Packed.bit] using
      (join_left (L:=1) (x:=control T) (y:=x) (j:=0) (by decide) h).symm
  simpa [Plan.Packed.bit] using
    (join_right (L:=1) (x:=control T) (y:=x) (i:=i) (n:=T) (j:=0) (by omega)).symm

theorem sweep_word (t x : Nat) : sweep t (literal x)=literal (evolve x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sweep,ih,evolve_add]
    funext i
    exact (E_bit (evolve x t) i).symm

theorem written (T x : Nat) : advance T (literal x)=literal (next T x) := by
  rw [advance,entered,sweep_word,next]

theorem words (T x n : Nat) : word T (literal x) n=literal (tape T x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,ih,written,tape]

theorem old (T x i : Nat) : (enter T x).testBit (T+i)=x.testBit i := by
  simpa [Plan.Packed.bit,enter,show T+i-T=i by omega] using
    (join_right (L:=1) (x:=control T) (y:=x) (i:=T+i) (n:=T) (j:=0) (by omega))

theorem recover (T x : Nat) : previous T (next T x)=x := by
  rw [previous,next,restore_eq]
  exact Nat.eq_of_testBit_eq fun i => (Nat.testBit_shiftRight ..).trans (old _ _ _)

theorem injective (T n : Nat) {x y : Nat} (e : tape T x n=tape T y n) : x=y := by
  induction n with
  | zero => exact e
  | succ n ih =>
    apply ih
    simpa only [tape,recover] using congrArg (previous T) e

theorem growth (T n : Nat) {x m : Nat} (h : Top x m) : Top (tape T x n) (m+T*n) := by
  induction n with
  | zero => simpa [tape]
  | succ n ih =>
    rw [tape,next,Nat.mul_succ]
    apply top_run
    constructor
    · rw [show m+(T*n+T)=T+(m+T*n) by omega,old,ih.1]
    intro i hi
    rw [show i=T+(i-T) by omega,old,ih.2 _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
