import Rule30.FlareScrubCut

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

private def collar : Nat := 0x5c1cdcca43cbe710b5bcb4841f4627477be478 % 2^143

private theorem flank : ∀ i : Fin 143,
    collar.testBit i.val=bit (47+((site 0+↑i.val)-site 11)) := by
  decide +kernel

/-- At a full return, a sufficiently long exact prefix arms the more
easterly station in the correct phase. -/
theorem outer {x : Row} {y : Nat} (r : Armed x (site 0)) (h : Top x (site 0) y)
    (s : y%2^143=collar) (v : (y>>>143)%16=8) :
    Armed x (site 11) ∧ Top x (site 11) (y>>>143) := by
  have e : Top x (site 11) (y>>>143) := h.higher 143
  refine ⟨⟨?_,(Rounds.packed e _).trans v⟩,e⟩
  intro i hi
  by_cases g : i<site 0
  · rw [r.1 i g];apply same;unfold site;omega
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=site 0+↑j := ⟨(i-site 0).toNat,by omega⟩
  have b : j<143 := by unfold site at *;omega
  rw [h j,←flank ⟨j,b⟩,←s]
  rw [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and]

def changedHead (l : Bool) := Copy.flip (run (seed l true) 9) 183

def advanced (l b : Bool) := Rounds.cycle (fuel l b) >>> 143
def stopped (l : Bool) := Rounds.depart 9 174 (fuel l true) 2 >>> 143

variable (l b : Bool)

theorem resting : Rounds.cycle (fuel l b)%16=8 := by
  cases l <;> cases b <;> decide +kernel

theorem dock : Armed (run (seed l b) 11) (site 11) ∧
    Top (run (seed l b) 11) (site 11) (advanced l b) := by
  have h := ready l b
  exact outer (h.rearmed ((Rounds.reading h (full l b)).trans (resting l b)))
    (Rounds.path h (full l b) (by decide))
    (by cases l <;> cases b <;> decide +kernel)
    (by cases l <;> cases b <;> decide +kernel)

theorem dockVeto : Armed (run (changedHead l) 2) (site 11) ∧
    Top (run (changedHead l) 2) (site 11) (stopped l) :=
  outer
    (Rounds.rearmFlip (i:=9) (r:=2) (e:=174) (ready l true) (full l true)
      (resting l true) (by decide) (by decide))
    (Rounds.track (i:=9) (e:=174) (ready l true) (full l true) 2 (by decide) (by decide))
    (by cases l <;> decide +kernel) (by cases l <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
