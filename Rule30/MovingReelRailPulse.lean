import Rule30.MovingReelRailReset

/-! Across all ticks a single diagnostic contact edit changes
exactly one reading of the stationary sensor. -/
namespace Rule30.MovingReel

def railMonitor (x : Row) (q : List Bool) (b : Bool) (p : List Bool) (k t : Nat) :=
  if t<railTime q b p k then run x t (-948)
  else run (railEdit x q b p k) (t-railTime q b p k) (-948)

variable {x y : Row} {s : Register} {q p : List Bool} {b : Bool} {k t : Nat}

theorem Inbound.switchQuiet (g : Inbound x y (b::p) s) (a : Bool) (l : t<afterContact p) :
    run x t (-948)=run (reroute x (b::p) a) t (-948) := by
  by_cases h : t<10
  · apply light_cone
    intro i _ u
    rw [reroute,if_neg (by unfold atRail;omega)]
  rw [show t=10+(t-10) by omega,run_add,run_add (reroute _ _ _)]
  exact g.step.quiet (g.switch a).step (by unfold afterContact at l;omega)

theorem Yard.pulse (g : Yard x sumStep (railProgram (q++b::p)) s) (k t : Nat) :
    run x t (-948)≠railMonitor x q b p k t ↔
    t=duration (railProgram (q++b::p))*(k+1)+1589 := by
  have u := railTime.total q b p k
  let j := railTime q b p k
  let d := duration (railProgram (q++b::p))*(k+1)
  rw [railMonitor]
  by_cases l : t<j
  · rw [if_pos l]
    have n : t≠d+1589 := by unfold d;unfold j at l;omega
    exact iff_of_false (fun h => h rfl) n
  rw [if_neg l]
  by_cases m : t<d
  · have r := (g.encounter k).switchQuiet (!b) (t:=t-j) (by unfold j;unfold d at m;omega)
    rw [←run_add,show railTime q b p k+(t-j)=t by unfold j at *;omega] at r
    exact iff_of_false (fun h => h r) (by change t≠d+1589;omega)
  have r := (g.summed k).compare (g.invertedSum k) (t-d)
  rw [←run_add,←run_add,show duration (railProgram (q++b::p))*(k+1)+(t-d)=t by
      change d+(t-d)=t;omega,
    show afterContact p+(t-d)=t-railTime q b p k by unfold d at *;omega] at r
  rw [r]
  change t-d=1589 ↔ t=d+1589
  omega

end Rule30.MovingReel
