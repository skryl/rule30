import Rule30.FlareLookoutVeto

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

variable {x : Row} {t j : Nat}

theorem earliestHit (p : releaseAt x j) :
    ∃ k, waiting x k ∧ releaseAt x k := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases u : ∃ i<j,releaseAt x i
    · obtain ⟨i,r,e⟩ := u
      exact ih i r e
    exact ⟨j,fun i r e => u ⟨i,r,e⟩,p⟩

theorem afterEdit (h : Ready x) (p : fired (run x 11)) (l : t<227) :
    ¬lit (run (veto x) t) := by
  obtain ⟨a,_,c⟩ := vetoed h p
  by_cases u : t<11
  · exact quiet a (by omega)
  have v := noneBefore c (t:=t-11) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact v

theorem singleVeto (h : Ready x) (r : Column.initialPair x t) :
    ∃ k, t=11*k+214 ∧ waiting x k ∧ releaseAt x k ∧
      let y := run x (11*k)
      Ready (run (veto y) 11) ∧
        (∀ i : Int, veto y i≠y i ↔ i=contact y) ∧
        (∀ i<225, ¬Column.pair (veto y) i) ∧
        (∀ i<227, ¬lit (run (veto y) i)) := by
  obtain ⟨j,p⟩ := (allTicks h).mp ⟨t,r.1⟩
  obtain ⟨k,a,b⟩ := earliestHit p
  have e := ((Column.time (armed h)).mp r).unique (event h a b)
  refine ⟨k,by omega,a,b,?_⟩
  rw [releaseAt,Nat.mul_succ,run_add] at b
  have q := again h a
  have z := vetoed q b
  refine ⟨z.2.2,isolated _,?_,fun _ l => afterEdit q b l⟩
  intro i l
  exact Column.quiet (armed z.1) (fun _ u => afterEdit q b (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
