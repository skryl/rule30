import Rule30.DoubleRelayBobbinTrackSoloPulse
import Rule30.CompassQueueSpliceRun
import Rule30.Plan.Pinned

/-! Nine observed highs force the eastern neighbor low on the tenth tick, independent of every exterior bit. A ten-tick periodic trace determines the next column west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Fence

open Plan.Pinned

def flash (d : Nat) := decide (d%10≠9)

theorem settled (x : Row) (h : ∀t<9,run x t 0=true) : run x 9 1=false := by
  let y : Row := fun i => if i≤0 then decide (i%2=0) else x i
  have a : Alternating y 0 := by
    refine ⟨rfl,fun i z => ?_⟩
    unfold y
    rw [if_pos (by omega),if_pos z]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have f := pin_of_alternating a
  have g (t : Nat) (l : t≤9) (i : Int) (p : 0<i) : run x t i=run y t i := by
    induction t generalizing i with
    | zero => exact (if_neg (show ¬i≤0 by omega) : y i=x i).symm
    | succ t ih =>
      have w : run x t (i-1)=run y t (i-1) := by
        by_cases z : i=1
        · rw [show i-1=0 by omega,h _ (by omega),f t]
        exact ih (by omega) _ (by omega)
      rw [run,run,Rule30.step,Rule30.step,w,ih (by omega) _ p,ih (by omega) _ (by omega)]
  exact (g 9 (Nat.le_refl _) 1 (by decide)).trans (nine f).1

theorem one {x : Row} {T : Nat} (h : ∀t<T+10,run x t 0=flash t)
    (t : Nat) (l : t+1<T+10) :
    run x t (-1)=decide (8≤t%10) := by
  have y := h (t+1) l
  rw [run,Rule30.step,h _ (by omega),show (0:Int)-1= -1 by decide] at y
  by_cases z : t%10=9
  · have a : run x t 1=false := by
      rw [←Nat.sub_add_cancel (by omega : 9≤t),run_add]
      apply settled
      intro j v
      rw [←run_add,h _ (by omega),flash,decide_eq_true (by omega)]
    simpa [localRule,flash,z,a,decide_eq_true (by omega : (t+1)%10≠9)] using y
  rw [localRule,flash,decide_eq_true z, Bool.true_or,Bool.xor_true,flash] at y
  apply Bool.eq_iff_iff.mpr
  cases e : run x t (-1) <;> simp [e] at y ⊢ <;> omega

end Fence

end Rule30.DoubleRelay.Bobbin.Track.Solo
