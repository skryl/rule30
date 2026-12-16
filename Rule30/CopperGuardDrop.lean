import Rule30.CopperGuardRetryMiss
import Rule30.WatchHeadCanalFrontierLimit

/-!
A maximal-speed westbound difference has a unique first loss.
At that step the Rule 30 center blocks its eastern neighbor.
All western sites on and beyond the same diagonal then agree.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

def WestEqual (x y : Row) (u : Int) := ∀ i<u, x i=y i
def Arrives (x y : Row) (u : Int) (t : Nat) := run x t (u-↑t)≠run y t (u-↑t)

variable {x y : Row} {u : Int}

theorem preceding (a : WestEqual x y u) (t : Nat) :
    WestEqual (run x t) (run y t) (u-↑t) := by
  intro i l
  exact light_cone (fun j _ h => a j (by omega))

theorem pass (a : WestEqual x y u) (t : Nat) :
    Arrives x y u (t+1) ↔ Arrives x y u t ∧ run x t (u-↑t-1)=false := by
  have w := preceding a t
  rw [Arrives,show u-↑(t+1:Nat)=u-↑t-1 by omega,run,run,step,step,
    Int.sub_add_cancel,←w _ (by omega),←w (u-↑t-1) (by omega)]
  unfold Arrives
  exact (show ∀ l c r v,localRule l c r≠localRule l c v ↔ r≠v ∧ c=false by decide) _ _ _ _

theorem drowned {s : Nat} (a : WestEqual x y u) (g : ¬Arrives x y u s)
    (t : Nat) (l : s≤t) :
    ∀ i≤u-↑t, run x t i=run y t i := by
  have z : ¬Arrives x y u t := by
    induction t with
    | zero => rw [show s=0 by omega] at g;exact g
    | succ t ih =>
      by_cases h : s=t+1
      · rw [←h];exact g
      exact fun w => ih (by omega) ((pass a t).mp w).1
  intro i r
  by_cases e : i=u-↑t
  · rw [e];exact Classical.byContradiction z
  exact preceding a t i (by omega)

def Cut (x y : Row) (u : Int) (s : Nat) :=
  (∀ t≤s, Arrives x y u t) ∧
  run x s (u-↑s-1)=true ∧ run y s (u-↑s-1)=true ∧
  ∀ t>s, ∀ i≤u-↑t, run x t i=run y t i

theorem lost (a : WestEqual x y u) (g : Arrives x y u 1)
    (m : Nat) (z : ¬Arrives x y u m) :
    ∃ s, 1≤s ∧ s<m ∧ Cut x y u s := by
  induction m with
  | zero => exact False.elim (z ((pass a 0).mp g).1)
  | succ m ih =>
    by_cases h : Arrives x y u m
    · have v : run x m (u-↑m-1)=true := by
        cases e : run x m (u-↑m-1) with
        | false => exact False.elim (z ((pass a m).mpr ⟨h,e⟩))
        | true => rfl
      have p : 1≤m := by
        by_cases l : m=0
        · exact False.elim (z (by rw [l];exact g))
        omega
      refine ⟨m,p,Nat.lt_succ_self _,?_,v,?_,fun t l => drowned a z t l⟩
      · intro t l
        apply Classical.byContradiction
        intro e
        exact h (drowned a e m l _ (Int.le_refl _))
      rw [←preceding a m _ (by omega),v]
    obtain ⟨s,l,r,p⟩ := ih h
    exact ⟨s,l,by omega,p⟩

end Rule30.Copper.GuardDrop
