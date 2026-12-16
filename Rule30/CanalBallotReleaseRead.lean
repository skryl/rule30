import Rule30.CanalBallotReleaseBoot

/-! A retained one and a generated one persist as two symbols
on the diagnostic row. Five later readings expose a different
transient before the common cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
open Pending (Seed path admissible window projected)
set_option Elab.async false
set_option maxHeartbeats 23000000
set_option maxRecDepth 9700

variable {x : Row} {b : Int} {p q c u v : Bool} {k : Nat}

private theorem batch (p q c u v : Bool) : ∀ i : Fin 6,
    let j := 20+i.val
    let n := tick j-64
    let z := Gate.advance n 76 (Pending.tail p q c u v)
    admissible u v=true → (j≤20 ∨ Pending.active p q c u v=false) →
    Gate.toward n 76 (Pending.tail p q c u v) z=true ∧
    generatedTape (fun a => z.testBit a.val) j=(expected p q c u v j).tape := by
  cases p <;> cases q <;> cases c <;> cases u <;> cases v <;> decide +kernel

theorem finite (h : Seed x b p q c) (a : admissible u v=true)
    (d : Covers p q c u v k) (l : k<26) :
    sample (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  by_cases j : k<20
  · exact boot h u v j
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 20≤k by omega)
  have r : i<6 := by omega
  have t : 64≤tick (20+i) ∧ tick (20+i)≤266 :=
    (show ∀k : Fin 6,64≤tick (20+k.val) ∧ tick (20+k.val)≤266 by decide) ⟨i,r⟩
  obtain ⟨f,g⟩ := batch p q c u v ⟨i,r⟩ a d
  have w := ((h.tail u v).play f (by dsimp;omega)).2
  rw [sample,path,if_neg (by omega),if_neg (by omega),projected w (by dsimp;omega)]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
