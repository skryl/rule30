import Rule30.CompassRingTrial
import Rule30.CompassRingWindow

/-!
An absolute column of the original Ring. At site 15, the first two
ticks test the two head values. When the two starting residues agree,
the first differing lower tap is also the first differing tick at that
site. This gives the observation dates directly from the board.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
open HeadPilot (q live)
open Pulse (Word)
open Ruler (frame)

abbrev Trace := Nat → Bool

def column (x : Row) : Trace := fun t => run x t 15

def read (w : Word) := column (code.row w)

def head (z : Trace) : Option Bool :=
  if z 0 then some false else if z 1 then some true else none

theorem headBits (w : Word) :
    read w 0=decide (w.head?=some false) ∧ read w 1=decide (w.head?=some true) := by
  unfold read column
  rw [encoded]
  rw [run,run,run,Rule30.step]
  refine ⟨(data 0 w).2,?_⟩
  change localRule (row 0 w 14) (row 0 w 15) (row 0 w 16)=_
  rw [arrival _ _ _ (by decide),arrival _ _ _ (by decide),arrival _ _ _ (by decide)]
  generalize w.head?=b
  cases b with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem first (w : Word) : head (read w)=w.head? := by
  rw [head,(headBits w).1,(headBits w).2]
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

def tick (k : Nat) : Nat := (15-q.tap k).toNat

theorem below (k : Nat) : q.tap k< -2 := by
  obtain ⟨a,b,_⟩ := q.geometry k
  change (-2:Int)-↑(q.distance k)=q.tap k at b
  omega

theorem cross (k : Nat) : q.tap k+↑(tick k)=15 := by
  have := below k
  unfold tick
  omega

theorem order {k m : Nat} (h : k<m) : tick k<tick m := by
  have a := q.decreasing h
  have b := cross k
  have c := cross m
  omega

theorem later (k : Nat) : k+17<tick k := by
  induction k with
  | zero => have := below 0; have := cross 0; omega
  | succ k ih => have : tick k<tick (k+1) := order (Nat.lt_succ_self k); omega

private theorem high {s u : Nat} (a : s%13=u%13) (i : Int) (hi : 0≤i) :
    live s i=live u i := by
  rw [live,live,HeadPilot.mod26 _ _ hi,HeadPilot.mod26 (32*u+1) _ hi,
    show (32*s+1)%26=(32*u+1)%26 by omega]

theorem low (s : Nat) (i : Int) (hi : i≤0) : live s i=q.stream s i := by
  rw [live,HeadPilot.reference,HeadPilot.lower _ _ hi]

theorem change {s u k m : Nat} (a : s%13=u%13) (e : s=u+2^k*(2*m+1)) :
    Rightmost (live s) (live u) (q.tap k) := by
  have := below k
  constructor
  · rw [low _ _ (by omega),low _ _ (by omega),e,q.stride,decide_eq_true (by omega),
      Bool.xor_true]
    simp
  intro i h
  by_cases b : 0≤i
  · exact high a _ b
  rw [low _ _ (by omega),low _ _ (by omega),e,q.periodic _ _ _ i h]

/-- The signal is the earliest possible distinction on the entire right
half-line from 15. The same difference then travels right indefinitely. -/
theorem earliest {x y : Row} {k : Nat} (h : Rightmost x y (q.tap k)) :
    (∀ t<tick k, ∀ i≥(15:Int), run x t i=run y t i) ∧
    column x (tick k)≠column y (tick k) := by
  have a := cross k
  constructor
  · intro t ht i hi
    exact (h.after t).2 i (by omega)
  have g := (h.after (tick k)).1
  rw [a] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
