import Rule30.CopperGuardBeaconSignal

/-!
The two loading batches have no highs at residues 12 through
23. Consequently two high heads twelve commands apart cannot
both belong to the loader.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open GuardFork (span blocks zeros mark)
open GuardSentinel (program key input socket)

theorem shifted (p : Program) (w : Word) (k a : Nat) (z : a≤6)
    (e : (k+a)%24≠6) (f : (k+(a+1))%24≠6) :
    Safe k (blocks (fun b => mark (span (program p)) (a+b.toNat)) w) := by
  induction w generalizing k with
  | nil => exact nil _
  | cons b w ih =>
    rw [blocks]
    apply chain
    · exact safeMark _ _ _ (by cases b <;> simp [Bool.toNat] <;> omega)
    apply ih <;>
      rw [GuardFork.markSize _ _ (by
        have := GuardFork.large (program p)
        cases b <;> simp [Bool.toNat] <;> omega),span24] <;> omega

theorem lowInput (p : Program) (w : Word) (a : Nat) (g : 12≤a%24) :
    Safe (30-a%24) (GuardFork.input (program p) w true) := by
  apply extend (by omega)
  apply chain
  · exact shifted p w _ 6 (by decide) (by omega) (by omega)
  rw [GuardFork.literalSize,cost24,GuardFork.extra,if_pos rfl]
  exact extend (by omega) (blank _ _)

theorem lowOutput (p : Program) (w : Word) (a : Nat) (g : 12≤a%24) :
    Safe (30-a%24+GuardFork.index (program p) w) (GuardFork.output (program p) w true) := by
  have h : GuardFork.index (program p) w%24=3 := by
    rw [GuardFork.index,GuardFork.early,GuardFork.cycle,cost24]
    omega
  apply extend (by omega)
  apply extend (by omega)
  exact shifted p w _ 4 (by decide) (by omega) (by omega)

theorem lowBoot (p : Program) (v : Word) (k : Nat) (a : k<GuardFork.enter (program p) v)
    (f : 12≤k%24) : (GuardFork.current (program p) v true k).tape.headD true=false := by
  by_cases g : k<GuardFork.index (program p) v
  · exact safeHead (GuardFork.start (program p) v true) _ k (lowInput p v k f)
      (by change k<(GuardFork.input (program p) v true).length;rw [(GuardFork.length ..).2];exact g)
      (by omega)
  have l : k<GuardFork.send (program p) v := by
    rw [GuardFork.enter] at a
    have h : GuardFork.send (program p) v%24=5 := by
      rw [GuardFork.send,GuardFork.index,GuardFork.early,GuardFork.cycle,cost24]
      omega
    omega
  let j := GuardFork.index (program p) v
  rw [show k=j+(k-j) by unfold j;omega,GuardFork.transition,GuardFork.generated]
  exact safeHead (GuardFork.cfg (program p) 3 (GuardFork.output (program p) v true)) _ (k-j)
    (lowOutput p v k f) (by
      change k-j<(GuardFork.output (program p) v true).length
      rw [GuardFork.lengthOutput]
      rw [GuardFork.send] at l
      unfold j
      omega) (by unfold j;omega)

variable (p : Program) (w : Word)

theorem upperHalf {k u : Nat} (h : Visit p w k u) (a : k<key p w 0) (g : high p w k u) :
    k%24<12 := by
  apply Nat.lt_of_not_ge
  intro l
  have f : k<GuardFork.enter (program p) (GuardSentinel.guard w) := by
    unfold key GuardFork.inner at a
    omega
  have b := lowBoot p _ k f l
  exact Bool.noConfusion (b.symm.trans (((physical p w h).2.1).symm.trans g))

end Rule30.Copper.GuardBeacon
