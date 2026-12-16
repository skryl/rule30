import Rule30.HiddenTileHollyFourTagPeriod

/-! Every third step appends 110 behind one old zero. The generated
bits become the next three heads after that zero. The middle one
is the next physical head contact, which controls the next append. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station.Tag
open Ivy.Fifo (Word line)

variable {x : Row}

theorem loop (g : Ready x repeatN 0 0) (m : Nat) :
    read x (3*m)=[true,false] ∧
    read x (3*m+1)=[false,true,true,false] ∧
    read x (3*m+2)=[true,true,false] := by
  obtain ⟨u,v,w⟩ := cycle 0 m
  rw [actual g,actual g,actual g,runStep 0,runStep 0,runStep 0,u,v,w]
  decide +kernel

theorem generated (g : Ready x repeatN 0 0) (m : Nat) :
    admit x false (3*m)=(!pin x (3*m)) ∧
    head x (3*m+1)=true ∧
    [!head x (3*m+2),!head x (3*m+3),!head x (3*m+4)]=[true,true,false] ∧
    pin x (3*(m+1))=thirdSlot x (3*m+1) ∧
    head x (3*m+4)=admit x false (3*m) := by
  have a := (g.circulates m).1
  obtain ⟨h,b,c,d⟩ := g.slots (3*m)
  rw [a] at b c d
  have v : admit x false (3*m)=true := (g.circulates m).2.2.2.2.1
  refine ⟨g.headGate _ (.inl a),(g.shift _).1.trans b,?_,?_,g.readback _⟩
  · rw [(g.shift (3*m+1)).1,(g.shift (3*m)).2.1,
      (g.shift (3*m+2)).1,(g.shift (3*m+1)).2.1,(g.shift (3*m)).2.2.1,
      g.readback,c,d]
    change [true,true,!admit x false (3*m)]=_
    rw [v];rfl
  rw [g.contact _ (.inl (g.circulates (m+1)).1),Nat.mul_succ,
    (g.shift (3*m+2)).1,(g.shift (3*m+1)).2.1]

theorem revised (g : Ready x repeatN 0 0) (m r : Nat) :
    let y := run (intervention x (3*m)) 5525
    simulation.Rel (CTS.next (CTS.initial program (seed false))) y ∧
    read y r=line program (seed false) (r+1) := by
  have a := g.broken m
  have e : CTS.next (CTS.initial program (seed false))=source 2 := by
    rw [firstConfig,step];rfl
  refine ⟨⟨2,_,a,e⟩,?_⟩
  rw [actual a,line,Ivy.Fifo.config,iterateSource,e]

theorem delayedAlarm (g : Ready x repeatN 0 0) (m t : Nat) :
    (found (beginAt (orbit x (3*m)) false) t ↔ ∃r,t=reportTime r) ∧
    (detector.fires (run (beginAt (orbit x (3*m)) false) t) ↔ ∃r,t=reportTime r) := by
  have r : Repeats repeatN 0 1 := ⟨by decide,fun _ _ => rfl⟩
  have eq (k : Nat) : deck repeatN k=deck repeatN 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have a : Repeats repeatN k 1 := ⟨r.1,fun _ _ => rfl⟩
      rw [a.same,ih]
  have h := g.after (3*m)
  rw [(cycle 0 m).1,Ready,eq] at h
  exact halted h _

theorem initialLoss (t : Nat) :
    run (start true) t sensor≠run (start false) t sensor ↔ ∃r,t=lossTime r :=
  lost baseReady t

theorem pulseValues (r : Nat) :
    run (start true) (lossTime r) sensor=true ∧ run (start false) (lossTime r) sensor=false := by
  have a := baseReady.pulse (2+r)
  rw [decide_eq_true (never _ _),show mark (2+r)=64012+lossTime r by
    unfold mark lossTime period;omega,run_add] at a
  have b : run (start true) (lossTime r) sensor=true := a
  have w := (initialLoss _).mpr ⟨r,rfl⟩
  rw [b] at w
  exact ⟨b,by cases z : run (start false) (lossTime r) sensor <;> simp_all⟩

end Rule30.HiddenTile.Holly.Home.Four.Station.Tag
