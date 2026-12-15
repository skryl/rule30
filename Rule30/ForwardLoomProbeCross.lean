import Rule30.ForwardLoomProbeFront

/-! The actual disagreement travels west by one site at
every ordinary tick until reaching the stationary site. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control
open Seam (LeftOf)

variable {X Y : Row}

theorem transfer {i : Int} (l : LeftOf X Y i) (n : X (i+1)≠Y (i+1)) (e : X i=false) :
    step X i≠step Y i := by
  rw [step,step,←l _ (by omega),←l i (by omega),e]
  simpa only [Ne,localRule,Bool.false_or,Bool.xor_right_inj] using n

theorem crossing {r : Nat} (f : Fork X Y r)
    (w : ∀j≤r,run X j (↑r-↑j)=false) (j : Nat) (e : j≤r) :
    LeftOf (run X j) (run Y j) (↑r-↑j) ∧
      run X j (↑r-↑j+1)≠run Y j (↑r-↑j+1) := by
  refine ⟨f.1.propagate _,?_⟩
  induction j with
  | zero =>
    rw [show (↑r:Int)-↑(0:Nat)+1=1+↑r by omega]
    exact f.2
  | succ j ih =>
    rw [show (↑r:Int)-↑(j+1:Nat)+1=↑r-↑j by omega,run,run]
    exact transfer (f.1.propagate _) (ih (by omega)) (w _ (by omega))

theorem diagonal {r : Nat} {b : Bool} (h : Cleared (run X b.toNat) r) :
    ∀j≤r,run (run X (start r b)) j (↑r-↑j)=false := by
  intro j l
  have t := h _ l
  rw [←run_add,show b.toNat+(r+j)=start r b+j by unfold start;omega,run_add] at t
  exact t

variable {x y r : Nat} (h : Split x y r)
include h

theorem Split.at_stop :
    let t := stop r (extra x y r)
    let a := run (source x y r) t
    let b := run (second x y r) t
    LeftOf a b 0 ∧ a 1≠b 1 ∧ a 0=false := by
  let z := extra x y r
  have e : Cleared (run (source x y r) z.toNat) r := (skip _ _ _ _).2
  have d := diagonal e
  have f := crossing (h.fork (west x y r)) d r (Nat.le_refl _)
  have a := d r (Nat.le_refl _)
  rw [←run_add,Int.sub_self] at a
  unfold source at a
  rw [←run_add,←run_add,Int.sub_self,Int.zero_add] at f
  have l : start r z+r=stop r z := by unfold start stop;omega
  change start r (extra x y r)+r=stop r (extra x y r) at l
  rw [l] at f
  rw [l] at a
  exact ⟨f.1,f.2,a⟩

end Rule30.ForwardLoom.Probe
