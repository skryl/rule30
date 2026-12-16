import Rule30.ForwardLoomTandemBeat

namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control
open Rejoin (fits visit sweep)

theorem beforeClock (b c : Bool) (w : Word) :
    Clock (input b c w) 203 (receipt (trial b c) w) := by
  have e := plan (incoming b c).2.1 (first w)
  rw [lengths.1] at e
  have p := ((start b c w).join e).join (plan (incoming b c).2.2.1 (initial w))
  exact ⟨(emitted _ _ _).eq,p.high⟩

theorem prelude (b c : Bool) (w : Word) :
    Clock (input b c w) 263 (result (trial b c) w) := by
  let s := trial b c
  have h := plan (parked s).2.2.1 (bridge w)
  have e := plan (backAgain s).1 (second w)
  have f := plan (show fits [(true,false)] (arrive s)=true from rfl) (last w)
  rw [lengths.2.1] at h
  rw [lengths.2.2.1] at e
  have g := (((beforeClock b c w).join h).join e).join f
  exact ⟨(combined _ _ _).eq,g.high⟩

theorem clock {b c : Bool} (w : Word) (g : (b && c)=false) :
    Clock (input b c w) 320 (writer (trial b c) w) := by
  have a : (trial b c).hit=false := by cases b <;> cases c <;> exact g
  have e := plan (complete _ a).1 (tape (script w))
  rw [lengths.2.2.2] at e
  exact (prelude b c w).join e

theorem immediate (w : Word) : Missing (input true true w) 263 :=
  ⟨(atContact w).1.2,(prelude _ _ _).high⟩

theorem intact {b c : Bool} {w : Word} (h : verdict b c w=none) :
    ∀j,beat (input b c w) j=true := by
  by_cases a : (b && c)=true
  · rw [verdict,if_pos a] at h;contradiction
  rw [verdict,if_neg a] at h
  have g := Bool.eq_false_iff.mpr a
  have e : (trial b c).hit=false := by cases b <;> cases c <;> exact g
  have z : Seam.first (trial b c).phase w=none := by
    rw [show (trial b c).phase=(b || c) by cases b <;> cases c <;> rfl]
    cases u : Seam.first (b || c) w
    · rfl
    rw [u] at h;contradiction
  exact (clock w g).stays (never e z).2

end Rule30.ForwardLoom.Tandem
