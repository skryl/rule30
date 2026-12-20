import Rule30.LampStopStationInstantLoop

/-!
The same current-row decoder works on the diagnostic histories.
At the edited contact the older trailing bits survive. The appended
pair appears behind them at the next contact and cycles forever.
-/
namespace Rule30.LampStop.Station.Instant
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Cadence
open Quick.Stop.Free.Port.Triplet (Word Cfg before)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private def initial (a c : Bool) := advance (Independent.push (Plane.first a c) 3)

private theorem prepared (a c : Bool) : Plane.after a c=seedRow (initial a c) := by
  have p : Primed (seedRow (Plane.first a c)) :=
    Port.init (by cases a <;> cases c <;> decide +kernel)
  have q : Triplet.check (Independent.push (Plane.first a c) 3)=true := by
    cases a <;> cases c <;> decide +kernel
  rw [Plane.after,Plane.atThirty,show 14=3+11 by decide,run_add,Independent.restore p]
  exact Triplet.replay q

theorem atWrite (a c : Bool) :
    let y := observe (Plane.altered a c)
    reads y true [true,c,false] ∧ y.write=true := by
  have p : Primed (seedRow (Plane.first a c)) :=
    Port.init (by cases a <;> cases c <;> decide +kernel)
  have q : Independent.Entire (seedRow (Plane.first a c)) (Plane.first a c) :=
    fun j => east _ (j+1) j (by omega)
  have t := (q.path p (by decide : 8≤11)).change
  have r : Upper (Plane.altered a c) 95 (forward (Plane.first a c) 8 ^^^ 2^29) := by
    rw [Plane.atThirty]
    exact fun i _ => t i
  rw [upper r (by decide)]
  cases a <;> cases c <;> decide +kernel

private theorem finite (a c : Bool) : ∀ i : Fin 4,
    reads (snapshot (initial a c) i.val) (decide (i.val%2=1))
      (stateAt [a,true,c,false] (i.val+2)).tape := by
  cases a <;> cases c <;> decide +kernel

private theorem future (a c : Bool) (i : Nat) :
    reads (observe (run (Plane.after a c) (atTime i))) (decide (i%2=1))
      (stateAt [a,true,c,false] (i+2)).tape := by
  have u : before Plane.thirdState i := fun j _ h => Plane.ongoing ⟨j,h⟩
  have r : Rel 4 Plane.thirdState (Plane.after a c) := Plane.rejoin a c
  by_cases l : i<4
  · have v : Upper (Plane.after a c) (103+11*(2*i)) (initial a c) := by
      rw [prepared]
      exact east _ _
    have p : Cadence.offset (decide (i%2=1))≤8 := by unfold Cadence.offset;split <;> decide
    rw [atTime,show 22*i=11*(2*i) by omega,pins r.warm v (r.clock u) p]
    exact finite a c ⟨i,l⟩
  have m := endOfPrefix r u (by omega) (fun h => Plane.ongoing ⟨i,h⟩)
  have s : phase (iterateSource CTS.next Plane.thirdState i)=decide (i%2=1) := by
    rw [r.phaseAt u,show phase Plane.thirdState=false by decide,Bool.false_xor]
  rw [atTime,run_add,←s,Plane.agree a true c false (by omega)]
  exact m

/-- Restore a legal write on a separate copy at the first odd
contact. The new tape is then read directly on every contact row. -/
theorem edited (a c : Bool) (j : Nat) (l : 1≤j) :
    reads (observe (Plane.orbit a c (atTime j))) (decide (j%2=1))
      (stateAt [a,true,c,false] j).tape := by
  by_cases s : j=1
  · subst j
    rw [Plane.orbit,show atTime 1=30 by decide,if_neg (by decide),Nat.sub_self,run]
    cases a <;> exact (atWrite _ c).1
  obtain ⟨i,rfl⟩ : ∃ i,j=i+2 := ⟨j-2,by omega⟩
  have e : atTime (i+2)=30+(14+atTime i) := by
    rw [atTime,atTime,show (i+2)%2=i%2 by omega]
    omega
  rw [Plane.orbit,e,if_neg (by omega),Nat.add_sub_cancel_left,
    run_add,show (i+2)%2=i%2 by omega]
  exact future a c i

/-- No contact before the edit can change its decoded state.
The terminal branch on the unedited run is replaced by a live tape. -/
theorem switch (a c : Bool) :
    let y := Plane.orbit a c
    (observe (y 3)).tape=[a,false,c,false] ∧
    (observe (run (Plane.original a c) 30)).tape=[false,c,false] ∧
    (observe (y 30)).tape=[true,c,false] ∧
    (observe (y 47)).tape=[c,false,false,true] ∧
    (∀ k,(observe (y (atTime (4+k)))).tape=codeword (decide (k%2=1)) false) ∧
    (∀ t,y t 3=idle t) := by
  have e := fourth a false c false
  refine ⟨(correct (j:=0) (fun i h => e i (by omega))).2.1,
    (correct (j:=1) (fun i h => e i (by omega))).2.1.trans ?_,
    (edited a c 1 (by decide)).2.1.trans ?_,(edited a c 2 (by decide)).2.1.trans ?_,
    ?_,Plane.clock a c⟩
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a <;> rfl
  intro k
  rw [(edited a c (4+k) (by omega)).2.1,recurring (Or.inl rfl)]
  rfl

end Rule30.LampStop.Station.Instant
