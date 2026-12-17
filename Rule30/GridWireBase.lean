import Rule30.GridDelayFiveTapeStore

/-!
Interleave literal digits with high spacers. On the eastern end,
one spacer joins the same five-cell clock as the moving tape. The
alternating blank interval stays still until the first high arrives,
irrespective of the clock's activity.
-/
namespace Rule30.Grid.Wire
open DelayWord
open Ruler (frame)

abbrev Digits := Nat → Bool
def site (j : Nat) : Int := -31-2*↑j
def pad : Row := fun i => decide (i%2=0)
def row (w : Digits) : Row := fun i =>
  if i≤ -30 then if i%2=0 then true else w ((-31-i).toNat/2)
  else Five.seed i
def clear (w : Digits) (j n : Nat) := ∀ k<n,w (j+k)=false
def source (w : Digits) (j n : Nat) := clear w j n ∧ w (j+n)=true
def first (x : Row) (i : Int) (t : Nat) :=
  run x t i=true ∧ ∀ u<t,run x u i=false

theorem literal (w : Digits) (j : Nat) : row w (site j)=w j := by
  unfold row site
  rw [if_pos (by omega),if_neg (by omega),show (-31-(-31-2*↑j:Int)).toNat/2=j by omega]

theorem spacer (w : Digits) (j : Nat) : row w (site j+1)=true := by
  unfold row site
  rw [if_pos (by omega),if_pos (by omega)]

theorem foot (w : Digits) : Five.Tape.footer (row w) := by
  intro i l
  rw [row,if_neg (by omega)]

theorem positions (j n : Nat) : site (j+n)+↑(2*n)=site j := by
  unfold site
  omega

theorem step_two (j : Nat) : site (j+1)=site j-2 := by
  unfold site
  omega

theorem high (j : Nat) : pad (site j+1)=true := by
  simp only [site,pad,decide_eq_true_eq]
  omega

theorem low (j : Nat) : pad (site j)=false := by
  simp only [site,pad,decide_eq_false_iff_not]
  omega

theorem interval {w : Digits} {j n : Nat} (h : clear w j n)
    (i : Int) (l : site (j+n)<i) (u : i≤site j+1) : row w i=pad i := by
  unfold site at *
  rw [row,if_pos (by omega),pad]
  by_cases e : i%2=0
  · simp [e]
  let k := (-31-i).toNat/2-j
  have f : (-31-i).toNat/2=j+k := by unfold k;omega
  rw [if_neg e,f,h k (by unfold k;omega),decide_eq_false e]

/-- No assumption on the row to the right of the high boundary. -/
theorem still {x : Row} {r b : Int} (h : ∀ i,r<i → i≤b → x i=pad i)
    (e : b%2=0) (t : Nat) (i : Int) (l : r+↑t<i) (u : i≤b) :
    run x t i=pad i := by
  induction t generalizing i with
  | zero => exact h i (by omega) u
  | succ t ih =>
    rw [run,step,ih _ (by omega) (by omega),ih _ (by omega) u,localRule]
    by_cases c : i%2=0
    · simp [pad,c,show (i-1)%2≠0 by omega]
    rw [ih _ (by omega) (by omega)]
    simp [pad,c,show (i-1)%2=0 by omega,show (i+1)%2=0 by omega]

theorem ahead {w : Digits} {j n : Nat} (h : clear w j n)
    (t : Nat) (i : Int) (l : site (j+n)+↑t<i) (u : i≤site j+1) :
    run (row w) t i=pad i :=
  still (interval h) (by unfold site;omega) t i l u

theorem quiet {w : Digits} {j n : Nat} (h : clear w j n) (t : Nat) (l : t<2*n) :
    run (row w) t (site j)=false := by
  rw [ahead h _ _ (by have := positions j n;omega) (by omega),low]

theorem boundary {w : Digits} {j n : Nat} (h : clear w j n) (t : Nat) (l : t≤2*n) :
    run (row w) t (site j+1)=true := by
  rw [ahead h _ _ (by have := positions j n;omega) (by omega),high]

end Rule30.Grid.Wire
