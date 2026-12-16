import Rule30.TrackChimeFrostFlightRibbonClock

/-! A nonempty initial ribbon has extra data throughout its interior,
but its whole strict western side (in the right-moving frame)
agrees with the singleton, at every age. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem shallow (t : Nat) (k : Int) (h : k= -1 ∨ k= -2) :
    Ruler.frame spark t (15+k)=decide (t%2=1) := by
  induction t with
  | zero => rw [Ruler.origin];unfold spark;rw [decide_eq_false (by omega)];rfl
  | succ t ih =>
    have r := (anchor t 15 (by omega)).trans edgeSpark.1
    have f : (Ruler.frame spark t (15+k+1) || Ruler.frame spark t (15+k+2))=true := by
      rw [Bool.or_eq_true]
      rcases h with h|h
      · left;rw [show (15:Int)+k+1=15 by omega,r]
      right;rw [show (15:Int)+k+2=15 by omega,r]
    rw [forward,ih,f,Bool.xor_true]
    apply Bool.eq_iff_iff.mpr;simp;omega

theorem wing (w : Word) (t : Nat) (k : Int) (h : k<0) :
    Ruler.frame (row w) t (edge w+k)=Ruler.frame spark t (15+k) := by
  induction t generalizing k with
  | zero =>
    rw [Ruler.origin,Ruler.origin,clear _ _ (.inl (by omega)),edgeSpark.2 _ (by omega)]
  | succ t ih =>
    by_cases e : k≤ -3
    · rw [forward,forward,ih k h,Int.add_assoc,Int.add_assoc,Int.add_assoc,
        Int.add_assoc,ih (k+1) (by omega),ih (k+2) (by omega)]
    rw [shallow _ k (by omega),band _ _ _ (by omega),voltage,
      clear _ _ (.inl (by omega))]
    have l : edge w+k<top w := by unfold top;omega
    simp [l]

def remap (x : Row) (B : Nat) : Row := fun i => run x B (i-13)

theorem observed (x : Row) (B t : Nat) (i : Int) :
    run (remap x B) t i=run x (B+t) (i-13) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,←Nat.add_assoc,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem sampled (w : Word) (t : Nat) (y : Int) (l : y<15) :
    run (remap (row w) (age w)) t (y+↑t)=run (seed w) t (y+↑t) := by
  have a := wing w (age w+t) (y-15) (by omega)
  rw [Ruler.frame,Ruler.frame,edge] at a
  rw [observed,seed,Flight.shift,show y+↑t-13=2-↑(age w)+(y-15)+↑(age w+t:Nat) by omega,a]
  congr 1 <;> omega

end Rule30.TrackChime.Frost.Flight.Ribbon
