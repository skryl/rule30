import Rule30.PentaTollEastStrikeGridWindow
import Rule30.PentaTollEastStrikeGridControl

/-! Periodic western admission policies on a single unedited orbit.
The observer always tests the same two words. In the mod-14 example
the receiver itself rejects off-phase highs, even during startup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

namespace Filter

variable {p : Program} {x : Row} {n r : Nat}

theorem profile (h : Held x (supply p 0) 1) : Window.Tracks x (event p x) :=
  fun k => (every h k).window

abbrev Repeats (p : Program) := Controller.Repeats p
abbrev install (p : Program) (n r : Nat) := controller.install p n r 1

theorem built (h : Repeats p n r) (u : List Bool) : (install p n r).row u=row p u :=
  controller.built h (fun k => (runs (seed p []) k).base) u

theorem unedited (h : Repeats p n r) (u : List Bool) :
    let x := (install p n r).row u
    (∀k, Held (run x (524288*k)) (supply p k) 1 ∧
      run x (524288*k+69537) 5=run x (524288*k+69108) 168 ∧
      run x (524288*k+69537) 4=(!run x (524288*k+69116) 165) ∧
      run x (524288*k+69556) (-8)=event p x k) ∧
    ∀t, pair x t ↔ ∃k,t=524288*k+70515 ∧ event p x k=true := by
  rw [built h]
  exact ⟨fun k => ⟨runs (seed p u) k,readings (seed p u) k⟩,Window.allTicks (profile (seed p u))⟩

end Filter

/-- Slot numbers are relative to startup. This is a period-14 western
program, not a modulus computed by the observer. -/
def policy : Filter.Program := fun k => if k%14=5 then 8 else 0
def lyric := Filter.install policy 0 14
def valid (x : Row) (k : Nat) : Prop :=
  k%14=5 ∧ run x (524288*k+69108) 168=true ∧ run x (524288*k+69116) 165=false

theorem periodic : Filter.Repeats policy 0 14 := by
  refine ⟨by decide,fun i _ => ?_⟩
  simp [policy,show (i+14)%14=i%14 by omega]

theorem criterion (x : Row) (k : Nat) : Filter.event policy x k=true ↔ valid x k := by
  have a : ∀g b,Filter.accepts 8 (StrikePort.digit g b)=true ↔ g=true ∧ b=false :=
    by decide +kernel
  have b : ∀g s,Filter.accepts 0 (StrikePort.digit g s)=false := by decide +kernel
  unfold Filter.event valid policy
  by_cases h : k%14=5
  · rw [if_pos h,a]
    simp [h]
  rw [if_neg h,b]
  simp [h]

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    lyric.row u j=u[(j-8).toNat]?.getD false := by
  rw [lyric,Filter.built periodic,Filter.row_eq,if_neg (by omega),if_neg (by omega)]

theorem contact (u : List Bool) (k : Nat) :
    run (lyric.row u) (524288*k+69556) (-8)=true ↔ valid (lyric.row u) k := by
  rw [lyric,((Filter.unedited periodic u).1 k).2.2.2,criterion]

theorem filtered (u : List Bool) (t : Nat) :
    pair (lyric.row u) t ↔ ∃k,t=524288*k+70515 ∧ valid (lyric.row u) k := by
  rw [lyric,(Filter.unedited periodic u).2 t]
  simp only [criterion]

theorem oneSite (u : List Bool) (t : Nat) :
    single (lyric.row u) t ↔ ∃k,t=524288*k+70515 ∧ valid (lyric.row u) k := by
  rw [←filtered,lyric,Filter.built periodic]
  exact Window.equivalent (Filter.profile (Filter.seed policy u)) t

end Rule30.Penta.Toll.East.StrikeGrid
