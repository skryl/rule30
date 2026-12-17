import Rule30.LampEchoGate

/-!
The second beat is followed by two further uses of the comparison
settings. The two copies hold !v, then v again. Site three meanwhile
holds s AND v. This drives a final NAND whose register value is v → s.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev Repeat (x : Nat) (s v : Bool) :=
  Five (Quick.next x) (!v) (!v) false v true ∧
  Five (Quick.next (Quick.next x)) v v (s && v) false v

private theorem table : ∀ b s v : Bool, Repeat (second (result b) s v) s v := by decide +kernel

theorem extend (b : Bool) (u : Nat) (s v : Bool) :
    Repeat (second (memory b u) s v) s v := by
  have ta : Agree (tap (memory b u)) (tap (result b)) 149 := (headword b u).sweep.sweep
  have fi : Agree (first (memory b u) s) (first (result b) s) 104 :=
    approach 3 (changeOf ta 19 s) (by decide)
  have wr : Agree (write (memory b u) s) (write (result b) s) 96 := fi.sweep
  have se : Agree (second (memory b u) s v) (second (result b) s v) 80 :=
    approach 0 (changeOf wr 0 v) (by decide)
  have a : Agree (Quick.next (second (memory b u) s v))
      (Quick.next (second (result b) s v)) 72 := se.sweep
  have c : Agree (Quick.next (Quick.next (second (memory b u) s v)))
      (Quick.next (Quick.next (second (result b) s v))) 64 := a.sweep
  unfold Repeat Five
  rw [a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide),
    c 0 (by decide),c 1 (by decide),c 2 (by decide),c 3 (by decide),c 4 (by decide)]
  exact table b s v

/-- The zero-phase samples use register sites 1 and 2. Time zero
here is 4343. The original trajectory is obtained with s=v=b. -/
structure Echo (y : Row) (s v : Bool) : Prop where
  first : Beat y (!v)
  before : LampRelay.literal.fires y ↔ v=true
  later : LampRelay.literal.fires (run y 8) ↔ v=false
  restored : run y 16 1=v ∧ run y 16 2=v
  joint : run y 16 3=(s && v)
  test : LampRelay.literal.fires (run y 16) ↔ v=true ∧ s=false
  low : Quick.alarm.fires (run y 23) ↔ v=true ∧ s=false
  result : run y 24 1=(!v || s) ∧ run y 24 2=(!v || s)

theorem echo (b : Bool) (u : Nat) (s v : Bool) : Echo (back b u s v) s v := by
  let x := second (memory b u) s v
  have p := secondBeat b u s v
  obtain ⟨a,k,_⟩ := (check b s v u).2.2.2.2.2
  have h : Ready x := ⟨k.trans a.symm,fun l => Bool.noConfusion (l.symm.trans a)⟩
  have e : back b u s v=row x := backRow _ _ _ _
  have m : Repeat x s v := extend b u s v
  obtain ⟨⟨l,_,r,j,q⟩,d,f,g,w,z⟩ := m
  have lit : LampRelay.literal.fires (run (back b u s v) 8) ↔ v=false := by
    rw [e,h.pass,LampRelay.decoded h.next]
    unfold LampNand.transferOf transfer enable augend addend
    rw [l,r,j,q]
    cases v <;> decide
  have at16 : run (back b u s v) 16=row (Quick.next (Quick.next x)) := by
    rw [e,show 16=8+8 by decide,run_add,h.pass,h.next.pass]
  have trigger : LampNand.transferOf false (Quick.next (Quick.next x))=true ↔ v=true ∧ s=false := by
    unfold LampNand.transferOf transfer enable augend addend
    rw [d,g,w,z]
    cases v <;> cases s <;> decide
  have ans : enable (Quick.next (Quick.next (Quick.next x)))=(!v || s) := by
    rw [h.next.next.update]
    unfold enable operand
    rw [d,g,w,z]
    cases s <;> cases v <;> decide
  refine ⟨p,by rw [p.literal];cases v <;> decide,lit,by rw [at16];exact ⟨d,f⟩,by rw [at16];exact g,
    by rw [at16,LampRelay.decoded h.next.next];exact trigger,?_,?_⟩
  · rw [show 23=16+7 by decide,run_add,at16,h.next.next.readout]
    exact (and_iff_right (by decide : 7%8=7)).trans ((LampNand.zero_iff _).symm.trans trigger)
  rw [show 24=16+8 by decide,run_add,at16,h.next.next.pass]
  exact ⟨ans,h.next.next.next.1.trans ans⟩

end Rule30.Quick.LampEcho
