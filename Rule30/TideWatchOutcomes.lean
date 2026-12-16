import Rule30.TideWatchMark

/-! Fifteen exact first reports and one branch entering the
permanent oscillator. All checks reduce to packed arithmetic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode)

def plan (f g h : Bool) : Plan := fun n =>
  if n=9 ∧ f then some 36 else
  if n=27 ∧ g then some 52 else
  if n=63 ∧ h then some 87 else none

def due (b f g h : Bool) :=
  if !b then 68 else if f then 134 else if g then 310 else if h then 420 else 0

def trial (b f g h : Bool) := sensor (row b) (plan f g h)

theorem remote (f g h : Bool) : outside (plan f g h) := by
  intro n i q
  unfold plan at q
  repeat' first | split at q | contradiction | (cases q;decide)

theorem inactive (n : Nat) : plan false false false n=none := by simp [plan]

theorem plain (b : Bool) : trial b false false false=fun n => run (row b) n 6 := by
  funext n
  rw [trial,sensor,natural _ _ inactive]

set_option maxHeartbeats 20000000 in
theorem steady : good (seed true) (plan false false false) 374 ∧
    mode 374 (word (seed true) (plan false false false) 374)=true := by
  unfold good
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem verify (b f g h : Bool) (e : 0<due b f g h) :
    result (seed b) (plan f g h) (due b f g h) := by
  unfold result good
  cases b <;> cases f <;> cases g <;> cases h
  all_goals first | exact False.elim ((by decide : ¬0<0) e) | decide +kernel

theorem live : ∀t,trial true false false false t=tone t :=
  locked (remote _ _ _) steady.1 steady.2 (by intro n i _ e;rw [inactive] at e;contradiction)

theorem first (b f g h : Bool) (e : 0<due b f g h) :
    First (trial b f g h) (due b f g h) :=
  detected (remote _ _ _) (verify _ _ _ _ e)

theorem all (b f g h : Bool) :
    heard (trial b f g h) ↔ (!b || f || g || h)=true := by
  by_cases e : 0<due b f g h
  · have v : (!b || f || g || h)=true := by
      cases b <;> cases f <;> cases g <;> cases h <;> first | rfl | exact False.elim ((by decide : ¬0<0) e)
    exact iff_of_true ⟨_,(first b f g h e).1⟩ v
  have r : b=true ∧ f=false ∧ g=false ∧ h=false := by
    cases b <;> cases f <;> cases g <;> cases h <;> first | decide | exact False.elim (e (by decide))
  rcases r with ⟨rfl,rfl,rfl,rfl⟩
  exact iff_of_false (silence live) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
