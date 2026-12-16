import Rule30.FlareLookoutFlash
import Rule30.FlareLookoutMotion

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

/-- Each three-beat word already appears inside a single quiet round. -/
private theorem allWords : ∀ a b c : Bool, ∃ j : Fin 8,
    pulse j.val=a ∧ pulse (j.val+1)=b ∧ pulse (j.val+2)=c := by
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ⟨3,by decide⟩
  · exact ⟨4,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨7,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨6,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩

variable {x : Row} {t k : Nat}

theorem triples (h : Ready x) (g : waiting x 1) (a b c : Bool) :
    ∃ j : Nat, j<8 ∧ run x j 108=a ∧ run x (j+1) 108=b ∧ run x (j+2) 108=c := by
  obtain ⟨i,j⟩ := allWords a b c
  refine ⟨_,i.isLt,?_⟩
  rw [regular h g (by omega),regular h g (by omega),regular h g (by omega)]
  exact j

/-- Date recovery without supplying the start of a round. -/
theorem signature (h : Ready x) :
    initialFlash x t ↔ ∃ j, t=11*j+2 ∧ waiting x j ∧ releaseAt x j := by
  constructor
  · intro s
    obtain ⟨_,u⟩ := (allTicks h).mp ((direct h).mp ⟨t,s.1⟩)
    obtain ⟨j,g,b⟩ := earliestHit u
    have z := fast h g b
    refine ⟨j,?_,g,b⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt fun v => s.2 _ v z.1)
      (Nat.le_of_not_gt fun v => z.2 _ v s.1)
  rintro ⟨j,rfl,g,b⟩
  exact fast h g b

theorem quietSample : waiting witness 1 := by
  intro j l b
  have e := (when accepts (k:=0) (fun _ u => by omega))
  rw [show j=0 by omega] at b
  have v := e.mp b
  exact (show choose (run witness (11*0))≠true by decide +kernel) v

theorem notice (h : Ready x) (s : initialFlash x t) :
    Column.initialPair x (t+212) ∧ first x (t+214) := by
  obtain ⟨j,rfl,g,b⟩ := (signature h).mp s
  exact ⟨clock h g b,event h g b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
