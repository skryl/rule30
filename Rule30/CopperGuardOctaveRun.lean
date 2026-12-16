import Rule30.CopperGuardOctaveMask

/-! Any prepared register stays on the Quick clock. The same
repeating physical NAND operation works with an unrestricted
right half, including nonperiodic binary inputs. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false


variable {x : Row} {d t : Nat}

theorem Armed.cycle (h : Armed x) : Stable x 0 8 ∧ Armed (run x 8) := by
  have m := (masks x).2.2.2.2.1.mpr h.2
  have b : Stable x 0 7 := h.1.stable (by intro i l f;omega)
  have v := (masks _).1.mp (readyLow.apply b m)
  have q : Stable x 0 8 := by
    apply h.1.stable
    intro i l f
    rwa [show i=7 by omega]
  exact ⟨q,(q 8 (by decide)).phase (by decide),
    (masks _).2.2.2.2.1.mp (readyReady.apply q m)⟩

theorem Armed.returns (h : Armed x) (n : Nat) : Armed (run x (8*n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.cycle.2

theorem Armed.always (h : Armed x) (t : Nat) : Cap (run x t) t := by
  have r := (h.returns (t/8)).cycle.1 (t%8) (by omega)
  rw [←run_add,show 8*(t/8)+t%8=t by omega] at r
  exact r.phase (by omega)

theorem Armed.quiet (h : Armed x) : Quiet x := by
  intro t
  have r : Stable x 0 t := by
    intro i _
    rw [Nat.zero_add]
    exact h.always i
  exact r.clean (Nat.le_refl _)

theorem Armed.nand (h : Armed x) :
    run x 8 1=Quick.nand (x 1) ((!x 3) && (!x 4) && x 5) := by
  let v := word x 1 9
  have r : Quick.Ready v := by
    have z := h.2
    unfold Quick.Ready plate at z
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
    unfold Quick.Ready v
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)]
    exact z
  have e : run x 8 1=run (Quick.row v) 8 1 := by
    apply light_cone
    intro i _ l
    rw [Quick.row]
    by_cases z : i≤0
    · rw [Quick.left _ _ z,h.1 i z]
    rw [show i=1+↑(i-1).toNat by omega,Quick.right]
    exact (word_bit _ _ (show (i-1).toNat<9 by omega)).symm
  rw [e,r.pass,Quick.row,Quick.edge]
  change Quick.enable (Quick.next v)=_
  rw [r.update,Quick.enable,Quick.operand]
  dsimp only [v]
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide)]
  rfl

theorem Armed.feedback (h : Armed x) (n : Nat) :
    run x (8*(n+1)) 1=Quick.nand (run x (8*n) 1)
      ((!run x (8*n) 3) && (!run x (8*n) 4) && run x (8*n) 5) := by
  rw [Nat.mul_succ,run_add,(h.returns n).nand]

end Rule30.Copper.GuardOctave
