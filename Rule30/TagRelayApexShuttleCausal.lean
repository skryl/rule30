import Rule30.TagRelayApexShuttleBranch

/-! A decision on an already written digit. At the WX expansion the
older X stays in front, and the first newly appended digit chooses a
later write. A one-cell change to that control prevents exhaustion.
The XX orbit supports the same experiment after arbitrarily many
complete renewals. All forward orbits below are ordinary Rule 30. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Serial (Edits)
set_option Elab.async false

/-- The unmodified WX crossing, or the same low control installed
on XX. -/
def low (x : Row) := replace (run x 440031) false

/-- Take the freshly written residue 2 through the next two returns. -/
def contact (x : Row) := run (low x) 1083918
def high (x : Row) := replace (contact x) true

variable {x : Row} {b : Bool}

theorem launch (g : Prepared x (initial b)) : run x 440031 42512=b :=
  (emitted g false).1

theorem initial_change (g : Prepared x (initial b)) (j : Int) :
    low x j≠run x 440031 j ↔ b=true ∧ j=42512 := by
  by_cases u : j=42512
  · subst j
    simp [low,replace,launch g]
  simp [low,replace,u]

theorem low_frame (g : Prepared x (initial b)) :
    Lamp.trace x (controls b false) (Retry.tick 0)=low x := by
  rw [←Nat.add_zero (Retry.tick 0),Lamp.suffix _ _ _ _ (by decide),run,Serial.frame,
    Serial.applyAt,Serial.read,launch g]
  cases b <;> rfl

theorem started (g : Prepared x (initial b)) (t : Nat) :
    Lamp.trace x (controls b false) (440031+t)=run (low x) t := by
  have p : ∀n,Retry.tick 0<Retry.tick n → controls b false n=none := by
    intro n h
    simp [controls,show n≠0 by unfold Retry.tick at h;omega]
  rw [←low_frame g,←Lamp.later _ _ _ p]
  rfl

theorem at_contact (g : Prepared x (initial b)) :
    Lamp.trace x (controls b false) (Retry.tick 2)=contact x :=
  started g 1083918

theorem generated (g : Prepared x (initial b)) : contact x 42512=false := by
  rw [←at_contact g,Lamp.sample,Spool.selected_value,(emitted g false).2.1]
  cases b <;> rfl

theorem single (g : Prepared x (initial b)) (j : Int) :
    high x j≠contact x j ↔ j=42512 := by
  by_cases z : j=42512
  · subst j
    simp [high,replace,generated g]
  simp [high,replace,z]

theorem raised (g : Prepared x (initial b)) (t : Nat) :
    Lamp.trace x (controls b true) (1523949+t)=run (high x) t := by
  have z : ∀n,Retry.tick 2<Retry.tick n → controls b true n=none := by
    intro n h
    simp [controls,show n≠0 by unfold Retry.tick at h;omega,
      show n≠2 by unfold Retry.tick at h;omega]
  have a : Serial.frame x (controls b true) 2=Serial.frame x (controls b false) 2 :=
    Lamp.Imprint.agree _ _ _ _ (by intro j h;simp [controls,show j≠2 by omega])
  have u : Lamp.trace x (controls b true) (Retry.tick 2)=high x := by
    rw [high,←at_contact g,←Nat.add_zero (Retry.tick 2),
      Lamp.suffix _ _ _ _ (by decide),Lamp.suffix _ _ _ _ (by decide),run,run,a]
    rw [show controls b false 2=none by cases b <;> rfl,
      show controls b true 2=some true by cases b <;> rfl,Serial.untouched]
    rfl
  rw [←u,←Lamp.later _ _ _ z]
  rfl

theorem original (g : Prepared x (initial b)) (t : Nat) :
    Lamp.trace x (controls b false) (1523949+t)=run (contact x) t := by
  rw [contact,←run_add,←started g]
  rw [←Nat.add_assoc]

/-- Ordinary Rule 30 on the two neighboring rows already writes the
opposite trailing digits at the next return. Both keep [3,2]. -/
theorem next_write (g : Prepared x (initial b)) :
    fifo 3 (Spool.read (run (contact x) 101928))=⟨0,[3,2,1]⟩ ∧
    fifo 3 (Spool.read (run (high x) 101928))=⟨0,[3,2,2]⟩ := by
  have a (e : Edits) : Lamp.trace x e (1523949+101928)=Serial.frame x e 3 := by
    rw [show 1523949+101928=541959*3+0 by decide,Lamp.before _ _ _ _ (by decide),run]
  rw [←original g,←raised g,a,a]
  exact ⟨(written g false).2.2.1,(written g true).2.2.1⟩

theorem drain (g : Prepared x (initial b)) (t : Nat) :
    Stamp.detector.fires (run (contact x) t) ↔ ∃j,t=3895641+541959*j := by
  rw [←original g,outcome g]
  constructor
  · rintro ⟨_,n,h,p⟩
    exact ⟨n-10,by omega⟩
  rintro ⟨j,rfl⟩
  exact ⟨rfl,10+j,by omega,by omega⟩

theorem saved (g : Prepared x (initial b)) (t : Nat) :
    ¬Stamp.detector.fires (run (high x) t) := by
  rw [←raised g,outcome g]
  simp

theorem wx (g : Prepared x 15) : contact x=run x 1523949 := by
  have a : low x=run x 440031 := by
    funext j
    exact Classical.byContradiction fun h => Bool.noConfusion
      (((initial_change (b:=false) g j).mp h).1)
  rw [contact,a,←run_add]

theorem wx_alarm (g : Prepared x 15) (t : Nat) :
    Stamp.detector.fires (run x t) ↔ ∃n,t=541959*n ∧ 10≤n := by
  have u : controls false false=Serial.quiet := by funext n;simp [controls,Serial.quiet]
  have v := outcome (change:=false) g false t
  rwa [u,Lamp.raw,and_iff_right rfl] at v

end Rule30.TagRelay.Apex.Pin.Shuttle
