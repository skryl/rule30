import Rule30.LampStopOctaveWatchRead
import Rule30.LampStopOctaveSupply

/-!
Combine a finite Octave program with a passive counted tail. The
finite cap changes only sites outside the earlier detector cones.
The handoff and checkerboard timing use only program lengths.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open HiddenTile.Restart (Past)
open Grid.Revisit.PhaseCounter.Delay
open Lookup (pin elapsed)

def start (v : List Op) (n : Nat) := origin (elapsed v) n+1224*↑v.length
def attach (i : Fin 8) (v : List Op) (n : Nat) (w : Row) : Row :=
  launch (tape (start v n) v w) (start v n) i
def board (i : Fin 8) (v : List Op) (u : List Unary.Op) : Row :=
  attach i v u.length
    (plate (origin (elapsed v) u.length) (last (elapsed v) u.length) (layout (elapsed v) u))

theorem supply (i : Fin 8) (v : List Op) (n : Nat) (w : Row) :
    Edge (run (attach i v n w) (elapsed v)) (origin (elapsed v) n) .a (execute v i) ∧
    ∀r,r<origin (elapsed v) n → run (attach i v n w) (elapsed v) r=w r := by
  obtain ⟨a,b⟩ := starts (tape (start v n) v w) (start v n) i
  have f := flow a b
  rw [show start v n-1224*↑v.length=origin (elapsed v) n by unfold start;omega] at f
  exact f

theorem installed (i : Fin 8) (v : List Op) (u : List Unary.Op) {d : Bool}
    (e : execute v i=pin d) :
    Ready (run (board i v u) (elapsed v)) (origin (elapsed v) u.length)
      (last (elapsed v) u.length) (layout (elapsed v) u) d := by
  refine ⟨?_,(supply _ _ _ _).2,fits _ _,by unfold origin;omega⟩
  rw [←e]
  exact (supply _ _ _ _).1

theorem exterior (i : Fin 8) (v : List Op) (u : List Unary.Op) :
    Past (board i v u) (-519-4*↑(last (elapsed v) u.length)-4*↑(elapsed v)) ∧
    ∀r,start v u.length+305≤r → board i v u r=false := by
  have z := tape_finite v (j:=start v u.length) (west (fits (elapsed v) u))
    (by unfold start origin;omega)
  refine ⟨?_,silent _ _ _⟩
  intro r l
  unfold board attach
  rw [(starts _ _ _).2 _ (by unfold start origin;omega)]
  exact z r l

private theorem agree {x y : Row} (v : List Op) (j i : Int)
    (h : ∀k,i+↑(elapsed v)≤k → k<j-1224*↑v.length → x k=y k) (l : i<j) :
    tape j v x i=tape j v y i := by
  induction v generalizing i j with
  | nil =>
    simp only [Lookup.elapsed,List.length_nil,Nat.mul_zero,Int.natCast_zero,Int.add_zero,
      Int.mul_zero,Int.sub_zero] at h
    exact h _ (Int.le_refl _) l
  | cons a v ih =>
    rw [tape,tape]
    have e := Stock.sameBlock (x:=tape (j-1224) v x) (y:=tape (j-1224) v y)
      (i:=i) (j:=j) (c:=0) a (by
        intro k b r
        rw [Int.add_zero]
        apply ih (i:=k) (j:=j-1224) _ r
        intro m z g
        simp only [Lookup.elapsed,List.length_cons] at h z
        exact h m (by omega) (by omega))
    simpa only [Int.add_zero] using e

private theorem eastAgree {x y : Row} {P : Nat} (h : ∀r : Int,0≤r+↑P → x r=y r)
    (t : Nat) (r : Int) (l : ↑t≤r+↑P) : run x t r=run y t r := by
  induction t generalizing r with
  | zero => exact h r l
  | succ t ih => rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem early (i : Fin 8) (v : List Op) (u : List Unary.Op)
    (t : Nat) (l : t<elapsed v) : ¬detector.fires (run (board i v u) t) := by
  let P := elapsed v
  let j := origin P u.length
  let w := Shield.shield j P (commands u)
  let y := attach i v u.length w
  have z (r : Int) (g : 0≤r+↑P) : board i v u r=y r := by
    unfold board y attach launch
    split
    · rename_i b
      apply agree _ _ _ _ b
      intro k a c
      have e := fits P u
      unfold Fits at e
      have d := Tally.installed (cover (last P u.length) (layout P u)) j 4
        (Wander.code (layout P u)++[.sample])
      exact Shield.agrees d (Shield.installed j P (commands u)) (i:=k)
        (by rw [(Wander.sizes _).2.2];unfold j P at *;omega)
        (by unfold start at c;unfold j P;omega)
    rfl
  intro bad
  apply Shield.early (supply i v u.length w).2
    (i:=0) (by unfold origin;omega) t l true
  intro k b
  rw [←eastAgree z _ _ (by unfold P;omega)]
  exact tail bad k b

end Rule30.LampStop.Octave.Watch
