import Rule30.MovingReelPayload

/-! Diagnostic only. Flip any one incoming contact once in any
pass. The recorded parity changes on that return. The unmodified
controller restores the correct parity one cycle later. -/
namespace Rule30.MovingReel

def railEdit (x : Row) (q : List Bool) (b : Bool) (p : List Bool) (k : Nat) :=
  reroute (run x (railTime q b p k)) (b::p) (!b)

def afterContact (p : List Bool) := 10*(p.length+1)

variable {x y : Row} {s r : Register} {q p : List Bool} {b : Bool} {k t : Nat}

theorem railTime.total (q : List Bool) (b : Bool) (p : List Bool) (k : Nat) :
    railTime q b p k+afterContact p=duration (railProgram (q++b::p))*(k+1) := by
  rw [Nat.mul_succ,railTime]
  simp only [railProgram,duration,farTime,afterContact,List.length_append,List.length_cons]
  omega

theorem Yard.railEdit (g : Yard x sumStep (railProgram (q++b::p)) s) (k : Nat) :
    let w := run x (railTime q b p k)
    let j := atRail (b::p)-1
    MovingReel.railEdit x q b p k j=(!w j) ∧
      ∀i,i≠j → MovingReel.railEdit x q b p k i=w i := by
  dsimp only
  have r := (g.reading k).1
  constructor
  · rw [MovingReel.railEdit,reroute,if_pos rfl,r]
  intro i l
  rw [MovingReel.railEdit,reroute,if_neg l]

theorem Yard.invertedSum (g : Yard x sumStep (railProgram (q++b::p)) s) (k : Nat) :
    Yard (run (MovingReel.railEdit x q b p k) (afterContact p)) sumStep (railProgram (q++b::p))
      (showBit (!railParity (q++b::p))) := by
  have u := ((g.encounter k).switch (!b)).endpoints
  rw [coming.bit,railParity,List.length_cons] at u
  rw [railParity.append,railParity,show (!(railParity q ^^ (b ^^ railParity p)))=
    (railParity q ^^ ((!b) ^^ railParity p)) by
      cases b <;> cases railParity q <;> cases railParity p <;> rfl]
  exact u

theorem Yard.restored (g : Yard x sumStep (railProgram (q++b::p)) s) (k n : Nat) :
    Yard (run (MovingReel.railEdit x q b p k)
      (afterContact p+duration (railProgram (q++b::p))*(n+1)))
      sumStep (railProgram (q++b::p)) (showBit (railParity (q++b::p))) := by
  rw [run_add]
  exact (g.invertedSum k).summed n

theorem Yard.uniform (g : Yard x sumStep (railProgram p) s)
    (h : Yard y sumStep (railProgram p) s) (t : Nat) :
    run x t (-948)=run y t (-948) := by
  let d := duration (railProgram p)
  let u := t%d
  let k := t/d
  have e : t=d*k+u := (Nat.div_add_mod _ _).symm
  have q := (g.each k).trip.isolated (h.each k).trip (show u<d from Nat.mod_lt _ (duration.pos _))
  rw [e,run_add,run_add y]
  exact Classical.byContradiction fun a => ((q.mp a).2 rfl)

theorem Yard.compare (g : Yard x sumStep (railProgram p) (showBit (railParity p)))
    (h : Yard y sumStep (railProgram p) (showBit (!railParity p))) (t : Nat) :
    run x t (-948)≠run y t (-948) ↔ t=1589 := by
  by_cases l : t<duration (railProgram p)
  · rw [g.trip.isolated h.trip l,sumStep.visible,sumStep.visible,selected.show,selected.show]
    cases railParity p <;> simp
  let d := duration (railProgram p)
  have u : ¬t=1589 := by unfold duration period at l;omega
  have q := (g.summed 0).uniform (h.summed 0) (t-d)
  rw [←run_add,←run_add,show duration (railProgram p)*(0+1)+(t-d)=t by
    rw [Nat.mul_one];unfold d;omega] at q
  simp [u,q]

end Rule30.MovingReel
