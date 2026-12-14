import Rule30.Quad.CommandRecallTrace

/-!
The fixed detector watches implication with incoming zero.
The first invocation of set cannot trigger it. The next possible
report occurs at tick 4080 and depends exactly on the record.
-/
namespace Rule30.Quad.Command.Recall
open Compact (Phase)
open Fresh (assign)

def detector := watch .imply false

variable {x : Row} {v : Motion.Tape}

theorem quietRead (h : Read x v) (t : Nat) (lo : 0<t) (hi : t<264) :
    ¬ Phase (run x t) := by
  by_cases pre : t<10
  · exact entering h t lo pre
  have i := Adapter.input (j:=1) h
  by_cases early : t<27
  · have a := exiting (v:=v) (b:=x 1) i (t-10) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at a
    exact a
  have w := Compact.processor.execute (v:=plan v) (b:=x 1) i
  change Motion.Left (run (run x 10) 17) (-21) (plan v) ∧
    ReturnMemory.Out (run (run x 10) 17) (-21) (!(x 1)) at w
  rw [←run_add] at w
  by_cases z : t<237
  · have a := flying w.1 w.2 ((t-27)/10) ((t-27)%10) (by omega) (by omega)
    rw [←run_add,show 10+17+(10*((t-27)/10)+(t-27)%10)=t by omega] at a
    exact a
  have r := w.2.advance (y:=head v) (k:=21) w.1 (top v)
  rw [←run_add] at r
  have a := ending (p:=x 1) r.1 r.2 (t-237) (by omega)
  rw [←run_add,show 10+17+10*21+(t-237)=t by omega] at a
  exact a

theorem silentStart (d : Bool) (t : Nat) (ht : t<8) :
    ¬ detector.fires (run (init d) t) := by
  have a : Input (init d) P.wire true := prepared _ _ _
  intro z
  obtain ⟨n,e,_,u⟩ := (timed a _ _ _).mp z
  rw [show n=0 by omega,starts a] at u
  contradiction

theorem silentIssue (d s : Bool) (t : Nat) (ht : t<536) :
    ¬ detector.fires (run (issued d s) t) := by
  have m : Read (issued d s) P.rotate.wire := (launch d).2.2.1.replace _
  have a := (transmit d s).1
  intro z
  by_cases lo : t<264
  · have r := guarantees z
    rw [←run_add] at r
    by_cases e : t+8<264
    · exact quietRead m (t+8) (by omega) e r
    rw [show t+8=264+(t+8-264) by omega,run_add] at r
    obtain ⟨n,u⟩ := (phase_iff a _).mp r
    omega
  rw [show t=264+(t-264) by omega,run_add] at z
  obtain ⟨n,e,q,_⟩ := (timed a _ _ _).mp z
  rw [show n=0 by omega] at q
  exact (by decide : (current P.rotate 0).op≠.imply) q

theorem report (d s b : Bool) (t : Nat) (ht : t≤3536) :
    detector.fires (run (chosen d s b) t) ↔ t=3536 ∧ b=false := by
  have a := (loaded d s b).1
  have z := census d s b
  rw [detector,timed a]
  constructor
  · rintro ⟨n,e,_,q⟩
    by_cases l : n<12
    · rw [(z.1 n l).1] at q
      contradiction
    by_cases m : n=12
    · rw [m,z.2.1] at q
      contradiction
    rw [show n=12+1 by omega,z.2.2.2.2] at q
    exact ⟨by omega,q⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨13,rfl,script ⟨13,by decide⟩,z.2.2.2.2⟩

def diagnostic (d s b : Bool) (t : Nat) :=
  if t<8 then run (init d) t
  else if t<544 then run (issued d s) (t-8)
  else run (chosen d s b) (t-544)

theorem first (d s b : Bool) (t : Nat) (ht : t≤4080) :
    detector.fires (diagnostic d s b t) ↔ t=4080 ∧ b=false := by
  rw [diagnostic]
  split
  · rename_i a
    simp [silentStart d _ a,show t≠4080 by omega]
  split
  · rename_i a
    simp [silentIssue d s (t-8) (by omega),show t≠4080 by omega]
  rw [report _ _ _ _ (by omega)]
  rw [show t-544=3536 ↔ t=4080 by omega]

theorem real (d : Bool) (t : Nat) : diagnostic d d (!d) t=run (init d) t := by
  rw [diagnostic,origin,retained,ordinary,raw,←run_add,←run_add]
  split
  · rfl
  split
  · rw [show 8+(t-8)=t by omega]
  rw [show 544+(t-544)=t by omega]

theorem unedited (d : Bool) (t : Nat) (ht : t≤4080) :
    detector.fires (run (init d) t) ↔ t=4080 ∧ d=true := by
  rw [←real,first _ _ _ _ ht]
  simp

theorem sequence (d : Bool) :
    let x := init d
    x 7=d ∧ run x 8 1=d ∧ run x 544 537=(!d) ∧
    run x 3808 7=(!d) ∧ run x 3816 1=(!d) ∧ run x 4080 6=d ∧
    (enabled (run x 3816) ↔ d=false) := by
  have e := wrote d d
  rw [ordinary] at e
  have z := controls d d (!d)
  dsimp only at z
  rw [retained,ordinary,←run_add,←run_add,←run_add,Bool.not_not] at z
  exact ⟨(launch d).1,(launch d).2.1,e,z.2.1,z.2.2.1,z.2.2.2.1,by simpa using z.2.2.2.2.1⟩

end Rule30.Quad.Command.Recall
