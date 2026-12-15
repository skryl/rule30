import Rule30.CompassGrowthCounterRaceStridePrefix

/-!
A realization using exactly the instruction dates visited by
the inertial reader. The first interval includes its 25 startup
ticks. No intermediate ticks are omitted from the proof.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
open Stop (detector)

structure Live (x y : Nat) (c : March.State) (t : Nat) : Prop where
  trail : Trail x y c t
  limit : x<y ∨ t≤March.testY y+1

variable {x y t k : Nat} {c : March.State}

theorem Live.next (v : Live x y c t) (l : ¬March.done c) :
    ∃ k,0<k ∧ k≤831 ∧ Live x y (March.single c) (t+k) ∧
      (∀n,0<n → n<k → (reader x y (t+n)).wait.val≠0) ∧
      ∀n,n<k → ¬detector.fires (run (run (March.physical x y) t) n) := by
  by_cases h : x<y
  · obtain ⟨d,s,g,b⟩ := Trail.cofinal h t
    obtain ⟨u,a,r,_,p,n⟩ := v.trail.inside b g
    exact ⟨u,a,r,⟨p,.inl h⟩,n,fun i _ e => March.later (March.never h) t ⟨i,e⟩⟩
  have f : Trail x y (March.halt (x-y)) (March.testY y+1) := (halting (by omega : y≤x)).trail
  have e : t≠March.testY y+1 := by
    intro u
    subst t
    exact l (by rw [v.trail.unique f];rfl)
  have g := v.limit
  obtain ⟨u,a,r,j,p,n⟩ := v.trail.inside f (by omega)
  refine ⟨u,a,r,⟨p,.inr j⟩,n,?_⟩
  intro i b
  rw [←run_add]
  exact March.silent (by omega)

theorem Live.finish (v : Live x y c t) (l : March.done c) :
    detector.eventually (run (March.physical x y) t) := by
  obtain ⟨n,e⟩ := v.trail.source
  have h := (March.outcome x y).mp ⟨n,by rw [e];exact l⟩
  have g := v.limit
  exact ⟨March.testY y+1-t,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact (March.trace h).1⟩

theorem warm (x y : Nat) : Live x y (March.start x y) 25 :=
  ⟨.start,(begins x y).safe⟩

def simulation : Two.Realizes March.program detector where
  Rel c z := (∃ x y t,Live x y c t ∧ z=run (March.physical x y) t) ∨
    (∃ x y,c=March.start x y ∧ z=March.physical x y)
  finish := by
    rintro c z (⟨_,_,_,v,rfl⟩|⟨x,y,rfl,rfl⟩) l
    · exact v.finish l
    cases l
  advance := by
    rintro c z (⟨x,y,t,v,rfl⟩|⟨x,y,rfl,rfl⟩) l
    · obtain ⟨k,a,_,n,_,e⟩ := v.next l
      exact ⟨k,a,.inl ⟨x,y,_,n,(run_add ..).symm⟩,e⟩
    obtain ⟨k,a,_,n,_,e⟩ := (warm x y).next l
    refine ⟨25+k,by omega,.inl ⟨x,y,_,n,rfl⟩,?_⟩
    intro u b
    by_cases g : u<25
    · exact March.silent (by unfold March.testY;omega)
    rw [show u=25+(u-25) by omega,run_add]
    exact e _ (by omega)

theorem installed (x y : Nat) :
    simulation.Rel (March.start x y) (Race.code.row (March.input x y)) :=
  .inr ⟨x,y,rfl,March.encoded _ _⟩

theorem realizes (x y : Nat) :
    Halts March.single March.done (March.start x y) ↔
      detector.eventually (Race.code.row (March.input x y)) :=
  simulation.correct (installed _ _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
