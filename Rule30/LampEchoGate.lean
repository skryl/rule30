import Rule30.LampEchoStages

/-!
The first NAND reads (!s,1), so it writes s. The second NAND reads
(v,v), so it writes !v. At the second test only the first register
copy is set to v. The other copy and site four still carry s.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- A NAND instruction starts one tick after the indicated row. -/
structure Beat (y : Row) (z : Bool) : Prop where
  enabled : y 1=true ∧ y 2=true
  literal : LampRelay.literal.fires y ↔ z=false
  computes : Pace.Computes (run y 1)
  answer : Pace.answer (run y 1)=z
  gate : Quick.alarm.fires (run y 7) ↔ z=false
  copies : run y 8 1=z ∧ run y 8 2=z
  timing : ∀ t, 0<t → t≤Pace.gap z →
    (Pace.clocked.fires (run y (1+t)) ↔ t=Pace.gap z)

variable {x : Nat} {z : Bool}

theorem beat (a : Pace.Active x) (h : Pace.answer (run (row x) 1)=z) :
    Beat (row x) z := by
  have m := Pace.computes a
  change Pace.Computes (run (row x) 1) at m
  have e : enable (Quick.next x)=z :=
    (Pace.update a).trans ((Pace.read a).2.2.symm.trans h)
  have d : LampNand.transferOf false x=true ↔ z=false := by
    rw [LampNand.zero_iff,←e,a.1.update,done,mark,nand]
    simp
  have u := m.2.2.1
  have k := m.2.2.2.1
  have l := m.2.2.2.2.1
  rw [h,←run_add] at u k l
  refine ⟨⟨a.2,a.1.1.trans a.2⟩,(LampRelay.decoded a.1).trans d,m,h,?_,⟨k,l⟩,?_⟩
  · obtain ⟨p,q,r⟩ := (gate_iff _ _).mp u
    rw [Quick.alarm,gate_iff,p,q,r];simp
  intro t p q
  rw [run_add]
  rw [←h] at q ⊢
  exact m.2.2.2.2.2 t p q

variable (b : Bool) (u : Nat) (s v : Bool)

theorem firstInputs :
    front b u s 4=s ∧ run (front b u s) 1 3=(!s) ∧
      run (front b u s) 1 4=true ∧ run (front b u s) 1 5=(!s) := by
  obtain ⟨_,c,d,e,f⟩ := (check b s false u).2.2.1
  rw [frontRow]
  let y := first (memory b u) s
  refine ⟨e,?_⟩
  change localRule (y.testBit 1) (y.testBit 2) (y.testBit 3)=(!s) ∧
    localRule (y.testBit 2) (y.testBit 3) (y.testBit 4)=true ∧
    localRule (y.testBit 3) (y.testBit 4) (y.testBit 5)=(!s)
  unfold y
  simp [localRule,c,d,e,f]

theorem firstBeat : Beat (front b u s) s := by
  obtain ⟨_,c,d,_⟩ := firstInputs b u s
  have h : Pace.answer (run (front b u s) 1)=s := by
    rw [Pace.answer,c,d]
    cases s <;> decide
  rw [frontRow] at h ⊢
  exact beat (active b u s) h

theorem firstCommand : Issue.command (run (front b u s) 1) ↔ s=false := by
  rw [Issue.command,(firstInputs b u s).2.2.2,and_iff_right (firstBeat b u s).computes.1]
  cases s <;> decide

theorem secondInputs :
    back b u s v 3=(!v) ∧ run (back b u s v) 1 3=v ∧ run (back b u s v) 1 4=v := by
  obtain ⟨_,c,d,e,f⟩ := (check b s v u).2.2.2.2.2
  rw [backRow]
  let y := second (memory b u) s v
  refine ⟨d,?_⟩
  change localRule (y.testBit 1) (y.testBit 2) (y.testBit 3)=v ∧
    localRule (y.testBit 2) (y.testBit 3) (y.testBit 4)=v
  unfold y
  simp [localRule,c,d,e,f]

theorem secondBeat : Beat (back b u s v) (!v) := by
  obtain ⟨_,c,d⟩ := secondInputs b u s v
  have h : Pace.answer (run (back b u s v) 1)=(!v) := by
    rw [Pace.answer,c,d]
    cases v <;> decide
  rw [backRow] at h ⊢
  obtain ⟨a,k,_⟩ := (check b s v u).2.2.2.2.2
  exact beat ⟨⟨k.trans a.symm,fun l => Bool.noConfusion (l.symm.trans a)⟩,a⟩ h

end Rule30.Quick.LampEcho
