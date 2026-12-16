import Rule30.HiddenTileHollyFourTag

/-! Shift the start to the actual head contact. The two initial rows
differ only there. No mutation of either run is needed. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station.Tag
open Ivy.Fifo (Word line)

def seed (b : Bool) : Word := [b,false]
def beginAt (x : Row) (b : Bool) : Row := if b then run x 64012 else patch x
def first (b : Bool) : Value := if b then 0 else 5
def reportTime (r : Nat) := 76027+period*r
def lossTime (r : Nat) := 76353+period*r
def Enter (c : CTS.Config program) (z : Row) :=
  ∃x b,Ready x repeatN 0 0 ∧ z=beginAt x b ∧ c=CTS.initial program (seed b)

variable {x : Row} {b : Bool}

theorem firstConfig (b : Bool) : CTS.initial program (seed b)=source (first b) := by
  cases b <;> rfl

theorem input (g : Ready x repeatN 0 0) (b : Bool) :
    beginAt x b 2571=(!b) := by
  have a : run x 64012 2571=false := (g.circulates 0).2.2.2.1
  cases b
  · rw [beginAt,if_neg (by decide),patch,Hub.replace,if_pos rfl,a]
  exact a

theorem oneCell (g : Ready x repeatN 0 0) (j : Int) :
    beginAt x true j≠beginAt x false j ↔ j=2571 := by
  by_cases a : j=2571
  · rw [a,input g,input g];decide
  simp [beginAt,patch,Hub.replace,a]

theorem returnTo (g : Ready x repeatN 0 0) (b : Bool) :
    Ready (run (beginAt x b) 5525) repeatN 1 (next false (first b)) := by
  cases b with
  | false => exact g.broken 0
  | true =>
    rw [beginAt,if_pos rfl,←run_add]
    exact g.advance

theorem startStep (g : Ready x repeatN 0 0) (b : Bool) :
    Rel (CTS.next (CTS.initial program (seed b))) (run (beginAt x b) 5525) := by
  rw [firstConfig,step]
  exact ⟨_,1,returnTo g b,rfl⟩

theorem remaining (g : Ready x repeatN 0 0) (b : Bool) (r : Nat) :
    read (run (beginAt x b) 5525) r=line program (seed b) (r+1) := by
  rw [actual (returnTo g b),line,Ivy.Fifo.config,iterateSource,firstConfig,step]

theorem shifted (x : Row) (t : Nat) :
    changed x 0 (64012+t)=run (beginAt x false) t := by
  rw [changed,if_neg (by unfold editTime;omega),show 64012+t-editTime 0=t by
    unfold editTime;omega]
  rfl

theorem live (g : Ready x repeatN 0 0) (t : Nat) :
    run (beginAt x true) (t+period) sensor=run (beginAt x true) t sensor ∧
    ¬found (beginAt x true) t ∧ ¬detector.fires (run (beginAt x true) t) := by
  have a := g.clock (64012+t)
  rw [Nat.add_assoc,run_add x 64012,run_add x 64012] at a
  refine ⟨a.1,?_,a.2.2⟩
  intro h
  apply (g.clock (64012+t)).2.1
  intro u l;rw [Nat.add_assoc,run_add x 64012]
  exact h u l

theorem lost (g : Ready x repeatN 0 0) (t : Nat) :
    run (beginAt x true) t sensor≠run (beginAt x false) t sensor ↔
      ∃r,t=lossTime r := by
  have d := g.difference 0 (64012+t)
  rw [shifted,run_add] at d
  rw [ne_comm]
  refine d.trans ?_
  apply exists_congr;intro r
  unfold mark lossTime period;omega

theorem halted (g : Ready x repeatN 0 0) (t : Nat) :
    (found (beginAt x false) t ↔ ∃r,t=reportTime r) ∧
    (detector.fires (run (beginAt x false) t) ↔ ∃r,t=reportTime r) := by
  have a := g.editAlarm 0 (64012+t)
  have f : found (beginAt x false) t ↔ observed x 0 (64012+t) := by
    simp only [found,observed,Nat.add_assoc,shifted]
  have z : (∃r,64012+t=anchor (3*0+2+r)) ↔ ∃r,t=reportTime r := by
    apply exists_congr;intro r
    unfold anchor period reportTime;unfold period;omega
  rw [←f,shifted,z] at a
  exact a

def switched : Simulation (@CTS.next program) (@CTS.halted program) detector where
  Rel c x := Enter c x ∨ simulation.Rel c x
  finish := by
    rintro _ _ (⟨z,b,g,rfl,rfl⟩|a) h
    · cases h
    exact simulation.finish a h
  advance := by
    rintro _ _ (⟨z,b,g,rfl,rfl⟩|a) h
    · refine ⟨5525,by decide,.inr (startStep g b),?_⟩
      intro j l w
      cases b
      · obtain ⟨r,e⟩ := (halted g j).2.mp w
        unfold reportTime at e;omega
      exact (live g j).2.2 w
    obtain ⟨r,l,u,q⟩ := simulation.advance a h
    exact ⟨r,l,.inr u,q⟩

theorem correct (g : Ready x repeatN 0 0) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program (seed b)) ↔
      detector.eventually (beginAt x b) :=
  switched.correct (.inl ⟨x,b,g,rfl,rfl⟩)

end Rule30.HiddenTile.Holly.Home.Four.Station.Tag
