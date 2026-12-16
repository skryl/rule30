import Rule30.DoubleRelayBobbinTrackHeddleSettleView

/-! The seventh return used in Settle.latch is sharp. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
open Packet
set_option Elab.async false

def rounds (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => Link.next (rounds z n)

def patch (k z : Nat) (east : Row) : Row :=
  install fun i => if i<2+↑k then z.testBit (i-2).toNat else east i

theorem launched (k z : Nat) (east : Row) :
    Ready (patch k z east) ∧ Has (patch k z east) 2 k z := by
  refine ⟨armed _,?_⟩
  intro i l
  rw [patch,install,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (2+↑i-2:Int).toNat=i by omega]

theorem throughRounds {x : Row} {z w : Nat} (h : Ready x) (p : Has x 2 w z)
    (t k : Nat) (l : k+11*t≤w) :
    Has (run x (11*t)) 2 k (rounds z t) := by
  induction t generalizing k with
  | zero => exact fun i b => p i (by omega)
  | succ t ih =>
    rw [show 11*(t+1)=11*t+11 by omega,run_add]
    exact Link.advance (h.returning t) (ih (k+11) (by omega))

theorem sample (k z : Nat) (east : Row) (t : Nat) (l : 11*t<k) :
    run (patch k z east) (11*t) 2=(rounds z t).testBit 0 := by
  obtain ⟨h,e⟩ := launched k z east
  exact (throughRounds h e t 1 (by omega) 0 (by decide)).symm

/-- Set sites 2 through 79 and leave all higher sites free. The
sixth return is high and the seventh is low. -/
theorem sharp (east : Row) :
    let x := patch 78 (0x10f683a/4) east
    Ready x ∧ run x 66 2=true ∧ run x 77 2=false := by
  refine ⟨(launched ..).1,?_⟩
  rw [show 66=11*6 by decide,show 77=11*7 by decide,sample _ _ _ _ (by decide),
    sample _ _ _ _ (by decide)]
  decide +kernel

theorem optimal (m : Nat) :
    (∀ x, Ready x → ∀ i, m≤i → run x (11*i) 2=true → run x (11*(i+1)) 2=true)
      ↔ 7≤m := by
  constructor
  · intro h
    have g := sharp (fun _ => false)
    apply Nat.le_of_not_lt
    intro f
    have q := h _ g.1 6 (by omega) g.2.1
    exact Bool.noConfusion (g.2.2.symm.trans q)
  exact fun e _ h _ l => latch h (Nat.le_trans e l) (Nat.le_succ _)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
