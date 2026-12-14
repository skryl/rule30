import Rule30.QuickLibraryPulseProgram

/-!
At every physical tick compare the same twelve cells. A report
occurs precisely at a check instruction with zero control. The
temporal exclusions apply to every adjacent pair of instructions.
-/
namespace Rule30.Quick.Seven.Library.Pulse
open Packet

def alarm : Detector where
  start := -11
  pattern := List.ofFn (fun i : Fin 12 => (681:Nat).testBit i.val)
  nonempty := by simp

variable {x : Row} {o : Op} {w k : Nat}

theorem alarm_iff : alarm.fires x ↔ Has x (-11) 12 681 := by
  constructor
  · intro h i hi
    have a := h ⟨i,by simpa only [alarm,List.length_ofFn] using hi⟩
    simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a.symm
  intro h i
  have a := h i.val (by simpa only [alarm,List.length_ofFn] using i.isLt)
  simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a.symm

private theorem command (o : Op) :
    (∀ i : Fin 11, o.code.testBit i.val=(681:Nat).testBit i.val) → o=.check := by
  cases o with
  | hold | check => decide +kernel
  | set b => cases b <;> decide +kernel
  | load b d => cases b <;> cases d <;> decide +kernel

theorem Issued.report (h : Issued x o) :
    alarm.fires x ↔ o=.check ∧ x 0=false := by
  rw [alarm_iff]
  constructor
  · intro a
    refine ⟨command o (fun i => ?_),?_⟩
    · exact (h _ i.isLt).trans (a _ (by omega)).symm
    · exact (a 11 (by decide)).symm
  rintro ⟨rfl,lo⟩ i hi
  by_cases lt : i<11
  · exact h _ lt
  rw [show i=11 by omega]
  exact lo.symm

private theorem first (o : Op) : ∀ u : Fin 4, ¬(∀ i : Fin 11,
    (evolve (Plan.Packed.join 1 11 o.code u.val) 1).testBit i.val =
      (681:Nat).testBit (i.val+1)) := by
  cases o with
  | hold | check => decide +kernel
  | set b => cases b <;> decide +kernel
  | load b d => cases b <;> cases d <;> decide +kernel

theorem Issued.first (h : Issued x o) : ¬ alarm.fires (run x 1) := by
  intro a
  let ext (i : Nat) := x (↑i)
  have upper : Has x (-11+↑(11:Nat)) 2 (Plan.Packed.pack ext 2) := by
    intro i hi
    simp [ext,Plan.Packed.pack_bit,hi]
  have low := (h.append upper).after (m:=11) 1 (by decide)
  apply Pulse.first o ⟨_,Plan.Packed.pack_lt ext 2⟩
  intro i
  have e := low i.val i.isLt
  have v := alarm_iff.mp a (i.val+1) (by omega)
  rw [show (-11:Int)+↑(i.val+1:Nat)= -11+↑(1:Nat)+↑i.val by omega] at v
  exact e.trans v.symm

-- A purported report k ticks before the next command forces a
-- conflicting pair or triple in that command.
private def size (k : Nat) := if k=1 ∨ k=3 ∨ k=4 ∨ k=7 ∨ k=8 then 3 else 2

private theorem after_alarm : ∀ k : Fin 10, 0<k.val →
    Steer.Cone.test 12 681 k.val (size k.val)=true := by decide +kernel

private theorem conflict (o : Op) : ∀ k : Fin 10, 0<k.val →
    ¬(∀ i : Fin (size k.val),
      (evolve 681 k.val).testBit i.val=o.code.testBit (k.val+i.val)) := by
  cases o with
  | hold | check => decide +kernel
  | set b => cases b <;> decide +kernel
  | load b d => cases b <;> cases d <;> decide +kernel

theorem before_command (pos : 0<k) (le : k<10) (h : Issued (run x k) o) :
    ¬ alarm.fires x := by
  intro a
  have q := Steer.Cone.sound (alarm_iff.mp a) (after_alarm ⟨k,le⟩ pos)
  apply conflict o ⟨k,le⟩ pos
  intro i
  have len : k+i.val<11 := by
    have lt : i.val<size k := i.isLt
    unfold size at lt
    split at lt <;> omega
  have e := h _ len
  rw [Int.natCast_add,←Int.add_assoc] at e
  exact (q _ i.isLt).trans e.symm

theorem quiet (h : Issued x o) {v : Op} (next : Issued (run x 11) v)
    (pos : 0<k) (le : k<11) : ¬ alarm.fires (run x k) := by
  by_cases e : k=1
  · rw [e]
    exact h.first
  apply before_command (o:=v) (k:=11-k) (by omega) (by omega)
  rwa [←run_add,show k+(11-k)=11 by omega]

theorem report (p : Program) (w n : Nat) :
    alarm.fires (run (start p w) (11*n)) ↔ p n=.check ∧ (word p w n).testBit 0=false := by
  rw [(issued _ _ _).report,←read]
  rfl

theorem exact_time (p : Program) (w t : Nat) :
    alarm.fires (run (start p w) t) ↔
      t%11=0 ∧ p (t/11)=.check ∧ (word p w (t/11)).testBit 0=false := by
  by_cases edge : t%11=0
  · have e := report p w (t/11)
    rw [show 11*(t/11)=t by omega] at e
    exact e.trans (and_iff_right edge).symm
  have a := issued p w (t/11)
  have b := issued p w (t/11+1)
  rw [Nat.mul_succ,run_add] at b
  have q := quiet a b (show 0<t%11 by omega) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at q
  simp [q,edge]

abbrev State := Nat × Nat
def advance (p : Program) (s : State) : State := (s.1+1,(p s.1).next s.2)
def done (p : Program) (s : State) := p s.1=.check ∧ s.2.testBit 0=false

def simulation (p : Program) : Simulation (advance p) (done p) alarm where
  Rel s x := x=seed (tape p s.1) s.2
  finish := by
    rintro ⟨n,w⟩ _ rfl hit
    refine ⟨0,?_⟩
    change alarm.fires (seed (tape p n) w)
    rw [supply p n]
    apply (seed_left _ _).issued.report.mpr
    exact ⟨hit.1,(seed_data _ _ 0).trans hit.2⟩
  advance := by
    rintro ⟨n,w⟩ _ rfl live
    have a : Issued (seed (tape p n) w) (p n) := by
      rw [supply p n]
      exact (seed_left _ _).issued
    have eq : run (seed (tape p n) w) 11=seed (tape p (n+1)) ((p n).next w) := by
      rw [supply p n,execute]
    have b : Issued (run (seed (tape p n) w) 11) (p (n+1)) := by
      rw [eq,supply p (n+1)]
      exact (seed_left _ _).issued
    refine ⟨11,by decide,eq,?_⟩
    intro i hi
    cases i with
    | zero =>
      intro fired
      obtain ⟨check,z⟩ := a.report.mp fired
      exact live ⟨check,(seed_data _ _ 0).symm.trans z⟩
    | succ i => exact quiet a b (by omega) hi

theorem correct (p : Program) (w : Nat) :
    Halts (advance p) (done p) (0,w) ↔ alarm.eventually (start p w) :=
  (simulation p).correct rfl

end Rule30.Quick.Seven.Library.Pulse
