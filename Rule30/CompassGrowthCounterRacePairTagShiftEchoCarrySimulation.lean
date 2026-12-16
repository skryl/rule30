import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryCode

/-!
A literal Simulation for the displayed input language.
Each nonempty source command advances the ordinary Rule 30
orbit by one tick. On an emptying trajectory the stationary
detector first fires three or five ticks after the final pop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall

def relates (c : Config) (z : Row) := ∃n y x t,
  c=source (wordIn n y x) t ∧ z=run (seed n y x) t ∧
  ((x ^^ y)=false ∨ t≤loopAt (block n) y)

theorem elapsed (n : Nat) (y : Bool) :
    loopAt (block n) y+(if y then 3 else 5)=date n := by
  unfold loopAt testAt firstAt count date
  cases y <;> simp <;> omega

theorem one_tick {c : Config} {z : Row} (a : relates c z) (l : ¬CTS.halted c) :
    relates (CTS.next c) (run z 1) ∧ ¬detector.fires z := by
  obtain ⟨n,y,x,t,rfl,rfl,_⟩ := a
  have h : (x ^^ y)=false ∨ t+1≤loopAt (block n) y := by
    by_cases k : (x ^^ y)=true
    · right
      by_cases q : loopAt (block n) y≤t
      · exact (l ((exhausted (block n) t y x).mpr ⟨k,q⟩)).elim
      omega
    exact .inl (Bool.eq_false_iff.mpr k)
  refine ⟨⟨n,y,x,t+1,?_,(run_add _ _ _).symm,h⟩,?_⟩
  · rw [source,plus]
    rfl
  intro f
  have p := (verdict n y x).mp ⟨t,f⟩
  have r := h.resolve_left (by rw [p];decide)
  have e := elapsed n y
  exact before (launch n y x) (by omega) f

theorem finish {c : Config} {z : Row} (a : relates c z) (l : CTS.halted c) :
    detector.eventually z := by
  obtain ⟨n,y,x,t,rfl,rfl,h⟩ := a
  have p := ((exhausted (block n) t y x).mp l).1
  have r := h.resolve_left (by rw [p];decide)
  have e := elapsed n y
  refine ⟨date n-t,?_⟩
  rw [←run_add,show t+(date n-t)=date n by omega]
  exact (detects (test_strip n y x)).mpr p

def simulation : Simulation (@CTS.next program) (@CTS.halted program) detector where
  Rel := relates
  finish := finish
  advance h p := by
    obtain ⟨e,d⟩ := one_tick h p
    exact ⟨1,by decide,e,fun j l => by rw [show j=0 by omega,run];exact d⟩

theorem starts (n : Nat) (y x : Bool) :
    simulation.Rel (CTS.initial program (wordIn n y x)) (code.row (wordIn n y x)) := by
  rw [installed]
  exact ⟨n,y,x,0,rfl,rfl,.inr (Nat.zero_le _)⟩

theorem realizes (n : Nat) (y x : Bool) :
    let w := wordIn n y x
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ detector.eventually (code.row w) :=
  simulation.correct (starts n y x)

theorem behavior (n : Nat) (y x : Bool) :
    let z := code.row (wordIn n y x)
    (∀t<date n,¬detector.fires (run z t)) ∧
    (detector.fires (run z (date n)) ↔ (x ^^ y)=true) ∧
    (detector.eventually z ↔ (x ^^ y)=true) := by
  dsimp only
  rw [installed]
  exact ⟨fun _ l => before (launch n y x) l,detects (test_strip n y x),verdict n y x⟩

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
