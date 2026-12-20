import Rule30.TrackSpoolQuotientDelaySpreadAdjust

/-!
Simultaneous literal readout at a moving contact. The same single-one
west preparation works for any precision. The finite set of sample
positions is shared by every word of a given length. Nothing samples
intermediate data to prepare another row.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
open Order (Word)

def start : Row := fun i => decide (i= -1)
def board (v : Code) (n : Nat) := Pace.Halve.board start 164 (align v n)
def time (v : Code) (n : Nat) := Pace.Halve.time (align v n)

theorem tails (v : Code) (n : Nat) :
    (∀i,i< -1 → board v n i=false) ∧
    ∀i,Pace.top 164 (align v n)+2521≤i → board v n i=false := by
  obtain ⟨h,y⟩ := Pace.Halve.exterior start 164 (align v n)
  refine ⟨?_,y⟩
  intro i l
  exact (h i (by omega)).trans (decide_eq_false (by omega))

theorem placed (v : Code) (n : Nat) :
    LampStop.Octave.Half.Front (board v n) 0 (time v n) (parity (Pace.Halve.value v)) := by
  have f := Pace.Halve.quotient start 164 (align v n)
  rw [(neutral v n).2] at f
  exact f

theorem head (v : Code) (n : Nat) :
    run (board v n) (time v n) (8+↑(time v n))=parity (Pace.Halve.value v) :=
  LampStop.Octave.Half.raw (placed v n)

theorem armed (v : Code) (n : Nat) : Time.west (board v n) 0=seed := by
  funext i
  have f := (Pace.Halve.exterior start 164 (align v n)).1
  rw [Time.west,board,f _ (by omega),start,seed]
  exact decide_eq_decide.mpr (by omega)

def ray (i : Nat) : Int := 0-1-↑(dial.tap i)

theorem read (v : Code) (n i : Nat) (h : i<n) :
    frame (board v n) (time v n) (ray i)=seen (Pace.Halve.value v/2) i := by
  have a := congrFun (physical (placed v n).1) (dial.tap i)
  rw [armed] at a
  obtain ⟨k,e⟩ := (neutral v n).1
  refine a.trans ?_
  rw [time,Pace.Halve.time,e,(neutral v n).2,Nat.add_comm (2^n*k),←concrete]
  exact dial.periodic lawful _ _ _ h

namespace Layout
variable (l : Layout)

def site (i : Nat) := ray (l.pos i)
theorem order {i j : Nat} (h : i<j) : l.site j<l.site i ∧ l.site i<0 := by
  have := dial.increasing (l.ordered h)
  unfold site ray
  omega

theorem literal (v : Code) (w : Word) (h : Pace.Halve.value v/2=l.pack 0 w)
    (k : Nat) (r : k<w.length) :
    let n := l.pos w.length
    let t := time v n
    run (board v n) t (l.site k+↑t)=w[k] := by
  change frame _ _ (l.site k)=_
  rw [site,Spread.read _ _ _ (l.ordered r),h,l.clean _ _ r]

end Layout
end Rule30.TrackSpool.Quotient.Delay.Spread
