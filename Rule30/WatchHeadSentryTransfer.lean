import Rule30.WatchHeadSentryEdit

/-! On the copy program, the written Queue cell reaches the stationary pin, whose value selects the eventual stationary verdict. The unedited rows never receive instructions after placement. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def readout (v : Bool) := run (board v).x 17233

theorem delivery (v : Bool) : readout v 29=v := (verified v).1.pin

theorem clean (a b : Bool) : ∀ i<29,readout a i=readout b i :=
  (verified a).1.same (verified b).1

theorem marker :
    First false (board true).x 17239 ∧
    (∀ t<17240, ¬(alarm false).fires (run (board false).x t)) :=
  ⟨(verified true).1.flag.2 rfl,(verified false).1.flag.1 rfl⟩

theorem verdicts :
    Watched.Control.First (board true).x 25310 ∧
    ¬Watched.alarm.eventually (board false).x := ⟨(verified true).2.1,(verified false).2.1⟩

theorem quietUntil (v : Bool) : quiet (board v).x 17233 := by
  obtain ⟨z,h,_,e,a,_⟩ := (verified v).1
  intro t ht
  by_cases p : t<20*861
  · exact a _ p
  rw [show t=20*861+(t-20*861) by omega,run_add,e]
  exact baseline h _ (by omega)

theorem remains (v : Bool) {n : Nat} (h : n≤17233) :
    Watched.alarm.eventually (run (board v).x n) ↔ v=true := by
  have g : Watched.Control.Gap (board v).x n (run (board v).x n) :=
    ⟨rfl,fun t l => quietUntil v _ (by omega)⟩
  exact g.eventual.symm.trans (verdict (verified v).2.1)

/-- Test the new symbol just after the append. Both inputs to this
transmission test start on the marked branch. -/
theorem sent (b : Bool) :
    let z := trial (run (board true).x 3136) 3180 b
    run z 14097 29=(!b) ∧ (Watched.alarm.eventually z ↔ b=false) := by
  dsimp only
  cases b
  · have e : run (board true).x 3136 3180=false := sender true
    rw [←e,identity,←run_add]
    rw [e]
    exact ⟨delivery true,(remains true (by decide)).trans (by simp)⟩
  have e : (!(run (board true).x 3136 3180))=true := by rw [sender];rfl
  have f : trial (run (board true).x 3136) 3180 true=edited := by
    rw [edited,flip,e]
  rw [f]
  exact ⟨suppression.1,⟨fun h => False.elim (suppression.2 h),fun a => False.elim (Bool.false_ne_true a.symm)⟩⟩

/-- For either complete history, setting just the stationary pin
determines whether the ordinary detector will ever fire. -/
theorem received (v b : Bool) :
    Watched.alarm.eventually (trial (readout v) 29 b) ↔ b=true := by
  by_cases p : b=v
  · subst b
    have a := identity (readout v) 29
    rw [delivery] at a
    rw [a]
    exact remains v (Nat.le_refl _)
  have e : (!v)=b := by cases b <;> cases v <;> simp_all
  have g := verdict (verified v).2.2
  rw [flip,show run (board v).x 17233=readout v from rfl,delivery,e] at g
  exact g

theorem unedited (v : Bool) :
    run (board v).x 3136 3180=(!(readout v 29)) ∧
    (Watched.alarm.eventually (board v).x ↔
      Halts CTS.next target.marked (CTS.next (initial v))) ∧
    (Watched.alarm.eventually (board v).x ↔
      Halts CTS.next target.marked (initial v)) := by
  rw [sender,delivery,mark,marked,verdict (verified v).2.1]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
