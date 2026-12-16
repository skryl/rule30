import Rule30.CopperGuardSentinelBlind

/-!
Exact lower bound in the installed clock's own tap numbering.
Even an observer knowing the input length and reading all ticks
cannot generally stop short of tap 32+48n on inputs of length n+1.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)

theorem sameTap (p : Program) (w : Word) (j : Nat)
    (a : j≤(socket p w).command+1) :
    (carrier p w).tap j=(base p).tap j := by
  let q := socket p w
  have l : q.ray≤(base p).tap j := by
    rcases Nat.eq_or_lt_of_le a with b|b
    · rw [b];exact Int.le_refl _
    exact Int.le_of_lt ((base p).decreasing b)
  have g := (base p).front (q.entry (input p w)) j
  rw [(base p).add] at g
  exact ((carrier p w).change j).unique (GuardMeet.transfer g
    (fun i h => q.above _ _ (Int.le_trans l (Int.le_of_lt h))))

theorem reachesCut (n : Nat) (b : Bool) :
    32+48*n≤(socket echo (trial n b)).command+1 := by
  change 32+48*n≤GuardFork.index (program echo) (guard (trial n b))+1
  unfold trial GuardFork.index GuardFork.early GuardFork.cycle GuardFork.cost GuardFork.zeros
  rw [length,List.length_append,List.length_replicate,List.length_singleton,
    show GuardFork.span (program echo)=24 from rfl]
  omega

def scan (j : Nat) (w : Word) (t i : Nat) :=
  strip echo w t ((carrier echo w).tap j+↑i)

theorem firstDifference (n t : Nat) :
    scan (32+48*n) (trial n true) t 0≠scan (32+48*n) (trial n false) t 0 ∧
    ∀ j<32+48*n,∀ i,scan j (trial n true) t i=scan j (trial n false) t i := by
  constructor
  · rw [scan,scan,sameTap _ _ _ (reachesCut n true),sameTap _ _ _ (reachesCut n false),
      Int.natCast_zero,Int.add_zero]
    exact (firstRay n t).1
  intro j h i
  have a (b : Bool) := Nat.le_trans (Nat.le_of_lt h) (reachesCut n b)
  rw [scan,scan,sameTap _ _ _ (a true),sameTap _ _ _ (a false)]
  exact (firstRay n t).2 _ (by have := (base echo).decreasing h;omega)

theorem necessary (bound : Nat → Nat) (judge : Nat → (Nat → Nat → Bool) → Prop)
    (correct : ∀ w : Word, judge w.length (scan (bound w.length) w) ↔
      Halts CTS.next CTS.halted (CTS.initial echo w)) (n : Nat) :
    32+48*n≤bound (n+1) := by
  apply Nat.le_of_not_gt
  intro h
  have b (v : Bool) : (trial n v).length=n+1 := by simp [trial,GuardFork.zeros]
  have e : scan (bound (n+1)) (trial n true)=scan (bound (n+1)) (trial n false) := by
    funext t i
    exact (firstDifference n t).2 _ (by omega) i
  have g := correct (trial n true)
  have a := correct (trial n false)
  rw [b,e,fate] at g
  rw [b,fate] at a
  exact Bool.noConfusion (g.mp (a.mpr rfl))

end Rule30.Copper.GuardSentinel
