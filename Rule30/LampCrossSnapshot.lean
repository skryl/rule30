import Rule30.LampCrossMemory

/-!
A single final positive word gives the old physical decisions on
the original unedited orbit. The only other argument of the decoder
is the index counting back from this observation.
-/
namespace Rule30.Quick.LampCross
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

variable {x : Nat}

/-- In this statement all observations use one uninterrupted Rule 30
evolution. The decoder receives neither the input x nor the elapsed
number m of earlier blocks. -/
theorem uneditedSnapshot (h : Ready x) (m n : Nat) :
    ∃ y, run (row x) (560*(m+1+n))=row y ∧
      let z := rewind n y
      let start := 560*m
      let tick := start+8*index (old z)
      let u := row x
      run u start=row (old z) ∧ Turn (run u tick) (time (old z)) (polarity (old z)) ∧
      Holds (run u (start+arrivalTick (old z))) 1 (arrivalWord z) ∧
      Holds (run u (tick+15)) 1 (alarmWord z) ∧
      (alarm.fires (run u (tick+15)) ↔ low z=true) ∧
      (Pace.clocked.fires (run u (tick+17)) ↔ low z=false) ∧
      (low z=true → Pace.clocked.fires (run u (tick+25))) := by
  let a := replay x (List.replicate m false)
  have p : run (row x) (560*m)=row a := (unedited h m).symm
  have k : Ready a := readyReplay h _
  have f := stays k false
  let z := block a false
  let y := replay z (List.replicate n false)
  have e : run (row x) (560*(m+1+n))=row y := by
    rw [show 560*(m+1+n)=560*m+560+560*n by omega,run_add,run_add,p,←untouched k]
    exact (unedited f n).symm
  have r : rewind n y=z := by
    have d := history f (List.replicate n false)
    rwa [List.length_replicate] at d
  have o : old z=a := previous k false
  have l : low z=polarity a := (reading k false).trans (Bool.xor_false _)
  have turn := nextTurn k
  have v := turn.ordinary
  have a' : Holds (run (row a) (8*index a+15)) 1 (alarmWord z) := by
    have v' := alarmRow k false
    dsimp only at v'
    rw [actual _ (show time a≤5 from (range _).2),←run_add] at v'
    rw [run_add,k.round]
    exact v'
  refine ⟨y,e,?_⟩
  dsimp only
  rw [r,o,run_add _ (560*m) (8*index a),run_add _ (560*m) (arrivalTick a),p]
  have b : Holds (run (row a) (arrivalTick a)) 1 (arrivalWord z) := arrivalRow k false
  refine ⟨rfl,turn,b,?_,?_,?_,?_⟩
  · rw [Nat.add_assoc,run_add,p]
    exact a'
  · rw [run_add _ (560*m+8*index a),run_add,p,l]
    have g := v.alarm
    rwa [←run_add] at g
  · rw [run_add _ (560*m+8*index a),run_add,p,l]
    have g := v.early
    rw [←run_add] at g
    exact g.trans (by simp)
  rw [run_add _ (560*m+8*index a),run_add,p,l]
  have g := v.delay
  rwa [←run_add] at g

end Rule30.Quick.LampCross
