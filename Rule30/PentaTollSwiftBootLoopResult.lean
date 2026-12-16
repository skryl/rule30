import Rule30.PentaTollSwiftBootLoopWatch

/-! The whole two-contact experiment on one fixed installation.
The two raw contact values control the return and the alarm. No
intervention or assumption about the behavior of the eastern tail
is used to relate them to these observations. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Loop
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem detector (b : Bool) (w : List Bool) (t : Nat) :
    sparse (run (row b w)) t ↔ plate.fires (run (row b w) t) := by
  constructor
  · intro e
    have h : 344≤t := by
      have := ((alarm b w t).mp e).1
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    apply ((watch (captured b w)).spatial n).mpr
    apply ((watch (captured b w)).taps n).mp
    simpa only [sparse,Nat.add_assoc,run_add (row b w) 344] using e
  intro e
  exact (Toll.follows (m:=run (row b w)) e (fun _ _ => run_add ..)).sparse

theorem reset (b : Bool) (w : List Bool) (r : Nat) (l : r<3) :
    run (row b w) (417566+139074*r) 4=false := by
  have d := (sent b w).2.2.2.2.data r
  rw [show r/3=0 by omega,←run_add] at d
  exact d

theorem result (b : Bool) (w : List Bool) :
    let x := rig.row (b::w)
    let a := run x 834444 220
    let c := run x 1251666 220
    x 220=b ∧ lights (run x 344)=[b,b,b] ∧
    (∀r,r<3 → run x (344+139074*r) 4=b ∧ run x (417566+139074*r) 4=false ∧
      run x (834788+139074*r) 4=a ∧ run x (1252010+139074*r) 4=c) ∧
    run x 904333 (-1)=a ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (∀t,sparse (run x) t ↔ t=1263245 ∧ a=false ∧ c=true) := by
  rw [installed]
  obtain ⟨u,d,e,f,_⟩ := sent b w
  refine ⟨read b w,u,?_,(heard b w).2,detector b w,alarm b w⟩
  intro r l
  refine ⟨?_,reset b w r l,(heard b w).1 r l⟩
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact d
  · exact e
  exact f

end Rule30.Penta.Toll.Swift.Hold.Boot.Loop
