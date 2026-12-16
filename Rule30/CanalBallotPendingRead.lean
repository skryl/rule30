import Rule30.CanalBallotPendingBoot

/-! Command 19 uses two slots. A single bit of the command-20
row can replace the entire result by the live singleton. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6200

variable {x : Row} {b : Int} {p q c u v : Bool} {k : Nat}

private theorem returned : ∀p q c u : Bool,
    generatedTape (fun i => (prior p q c u).testBit i.val) 19 =
      (first p q c u).tape := by decide +kernel

private theorem batch (p q c u v : Bool) : ∀ i : Fin 4,
    let j := 20+i.val
    let n := tick j-64
    let z := Gate.advance n 76 (tail p q c u v)
    admissible u v=true → (j≤limit p q c u ∨ active p q c u v=true) →
    Gate.toward n 76 (tail p q c u v) z=true ∧
    generatedTape (fun a => z.testBit a.val) j=(expected p q c u v j).tape := by
  cases p <;> cases q <;> cases c <;> cases u <;> cases v <;> decide +kernel

theorem Seed.head (h : Seed x b p q c) (u v : Bool) :
    sample (path x (b-41) u v) b 19=(expected p q c u v 19).tape := by
  change generatedTape (window (branch x (b-41) u) b) 19=(first p q c u).tape
  rw [projected (h.edited u) (by decide)]
  exact returned p q c u

theorem Seed.small (h : Seed x b p q c) (a : admissible u v=true)
    (d : Covers p q c u v k) (l : k<24) :
    sample (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  by_cases j : k<19
  · exact h.boot u v j
  by_cases z : k=19
  · rw [z];exact h.head u v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 20≤k by omega)
  have r : i<4 := by omega
  have t : 64≤tick (20+i) ∧ tick (20+i)≤100 :=
    (show ∀k : Fin 4,64≤tick (20+k.val) ∧ tick (20+k.val)≤100 by decide) ⟨i,r⟩
  obtain ⟨f,g⟩ := batch p q c u v ⟨i,r⟩ a d
  have w := ((h.tail u v).play f (by dsimp;omega)).2
  rw [sample,path,if_neg (by omega),if_neg (by omega),projected w (by dsimp;omega)]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
