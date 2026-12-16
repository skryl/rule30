import Rule30.TrackSeedCancel

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

variable {u v : Word} {t s : Nat} {a : Int}

theorem notLater (g : input u=run (input v) (t+1)) : False := by
  have h : ∀i,run (input u) 0 i=run (input v) (t+1) (i+0) := by
    intro i;rw [Int.add_zero,run,g]
  have f := (align h).2
  have q := (bound u).2.1
  rw [g,show -(pad u:Int)+1= -(pad v:Int)-t by omega,run,step,
    (left v t).2 _ (by omega),(left v t).1,localRule,Bool.true_or] at q
  cases q

theorem same (g : run (input u) t=run (input v) s) : u=v ∧ t=s := by
  induction t generalizing s with
  | zero =>
    cases s with
    | succ s => exact False.elim (notLater g)
    | zero =>
      have h : ∀i,run (input u) 0 i=run (input v) 0 (i+0) := by
        intro i;rw [Int.add_zero,g]
      have y := (align h).2
      unfold pad at y
      refine ⟨List.ext_getElem (by omega) ?_,rfl⟩
      intro i l r
      have p := congrFun g (-↑i)
      rw [run,run,data _ _ l,data _ _ r] at p;exact p
  | succ t ih =>
    cases s with
    | zero => exact False.elim (notLater g.symm)
    | succ s =>
      obtain ⟨x,y⟩ := ih (rewind g)
      exact ⟨x,by omega⟩

/-- Distinct inputs never share a full row, even after arbitrary
numbers of ticks and arbitrary spatial translation. -/
theorem disjoint (g : ∀i,run (input u) t i=run (input v) s (i+a)) :
    u=v ∧ t=s ∧ a=0 := by
  obtain ⟨rfl,_⟩ := align g
  obtain ⟨x,y⟩ := same (funext fun i => by simpa only [Int.add_zero] using g i)
  exact ⟨x,y,rfl⟩

end Rule30.TrackSeed
