import Rule30.ForwardLoomDialList

/-! Many equal-size silent inputs. The free first arm changes the
order of the initial rank discrepancy. The extra pairs of Ds preserve
the balanced signed value and fill the common length. -/
namespace Rule30.SparseTag.Ratio.Dial
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect renaming rank → charge
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (put)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Strike (U D)

def fill : Nat → Bits
  | 0 => []
  | n+1 => false::false::fill n

def record (n m : Nat) := body m m++fill (2*(n+1)-m)
def silent (n m : Nat) := inputs (closed (record n m))

theorem neutral (n : Nat) (z : Int) : (fill n).foldl put z=z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [fill,List.foldl_cons,List.foldl_cons,ih]
    simp [put];omega

theorem cells (n : Nat) : (fill n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fill,List.length_cons,List.length_cons,ih];omega

variable (n m : Nat)

theorem balanced : charge (record n m)=0 := by
  rw [record,charge,List.foldl_append,neutral,←charge,position];omega

theorem length (l : m≤2*(n+1)) : (silent n m).length=size n := by
  rw [silent,Lift.widthIn]
  simp only [closed,record,letters,List.length_append,List.length_map,List.length_cons,
    List.length_nil,cells,body,units,List.length_replicate,size]
  omega

theorem terminal : silent n (2*(n+1))=raw n false := by
  rw [silent,record,Nat.sub_self,fill,List.append_nil]
  change _=inputs (Depth.line (2*(n+1)) (2*(n+1)) false)
  rw [Depth.low]

theorem no : ¬Reaches (CTS.initial program (silent n m)) := by
  change ¬Reaches (atPhase 0 (inputs (closed (record n m))))
  rw [(load _).whole,false_or]
  have f := signal [record n m]
  rw [show book [record n m]=closed (record n m) by simp [book]] at f
  change ¬Live 0 (closed (record n m))
  rw [f]
  simp [zero,balanced]

theorem forever (i : Nat) : ¬CTS.halted (state program (silent n m) i) := by
  let w := record n m
  have h : state program (silent n m) (silent n m).length=atPhase 0 (stream (book [w])) := by
    have g := (load (closed w)).arrival []
    rw [List.append_nil,List.nil_append] at g
    rw [show book [w]=closed w by simp [book]]
    exact g
  have r (j : Nat) : ¬CTS.halted (At (state program (silent n m) (silent n m).length) j) := by
    rw [h]
    exact History.rewrites _ (balanced n m) _
  by_cases v : i<(silent n m).length
  · intro a
    have f (k : Nat) : At (state program (silent n m) i) k=state program (silent n m) i := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [At,iterateSource,show CTS.next (state program (silent n m) i)=_ by rw [CTS.next,a]]
        exact ih
    have y : state program (silent n m) (silent n m).length=state program (silent n m) i := by
      rw [state,show (silent n m).length=i+((silent n m).length-i) by omega,Focus.Path.plus]
      exact f _
    exact r 0 (by rw [y];exact a)
  rw [state,show i=(silent n m).length+(i-(silent n m).length) by omega,Focus.Path.plus]
  exact r _

end Rule30.SparseTag.Ratio.Dial
