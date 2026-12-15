import Rule30.CompassBellApertureSevenSoundPortDuoErase

/-!
The autonomous Rule 30 orbit feeds a first vetoed operand to Port.
On the slower arm, the primary pin is still high. The secondary
clause makes the decision.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Canal (Lower)

def rounds (a : Bool) := if a then 53 else 14
def signal (a : Bool) := test (rounds a)
def date (a : Bool) := signal a+8
def Last (x : Row) (a : Bool) :=
  x 4=a ∧ x 5=false ∧ x 6=false ∧ x 7=(!a) ∧ x 8=a

def checkLast (a : Bool) (_ z : Nat) :=
  z.testBit 3==a && !z.testBit 4 && !z.testBit 5 && z.testBit 6==(!a) && z.testBit 7==a

theorem last {z t : Nat} {a : Bool} (g : checkLast a t z=true) : Last (Canal.lay 0 t z) a := by
  simp only [checkLast,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at g
  exact ⟨(Canal.upper 0 t z 3).trans g.1.1.1.1,(Canal.upper 0 t z 4).trans g.1.1.1.2,
    (Canal.upper 0 t z 5).trans g.1.1.2,(Canal.upper 0 t z 6).trans g.1.2,
    (Canal.upper 0 t z 7).trans g.2⟩

theorem vetoed {x : Row} {a : Bool} (h : Last x a) : passes x=false := by
  rw [passes,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  cases a <;> rfl

theorem align {x : Row} {a : Bool} (h : Quiet x (signal a)) (g : Last (run x (signal a)) a)
    (l : Lower x 0 0) :
    Armed x ∧ Clear x (rounds a) ∧ sample x (rounds a)=false ∧ Break x (date a) := by
  have s : Armed x := ⟨l,fun i p=>h _ (by unfold signal test;omega)⟩
  have q : Clear x (rounds a) := by
    intro j r
    exact survive s (n:=j) (fun i d=>h _ (by unfold signal test at *;omega)) j (by omega)
  exact ⟨s,q,vetoed g,(departure s q (vetoed g)).2⟩

variable (a : Bool)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem reach : Canal.inspect (checkLast a) (signal a) 0 (payload a false)=true := by
  cases a <;> decide +kernel

theorem deliver :
    let x := physical a false
    Armed x ∧ Clear x (rounds a) ∧ sample x (rounds a)=false ∧
      Last (run x (signal a)) a ∧ Break x (date a) := by
  intro x
  obtain ⟨q,z,o,f⟩ := Canal.inspected (reach a) 0
  have u : Last (run x (signal a)) a := by
    unfold x physical
    rw [f]
    exact last o
  have e : Quiet x (signal a) := fun i l g => (q.1 i l).2 ((Canal.atZero _).mp g)
  have r := align e u (Canal.lower 0 0 (payload a false))
  exact ⟨r.1,r.2.1,r.2.2.1,u,r.2.2.2⟩

theorem locked : Canal.Off (physical a true) 0 :=
  Canal.silent (k:=52) (by cases a <;> decide +kernel) 0

theorem ongoing :
    let x := physical a true
    Armed x ∧ Rings x ∧ ∀n,sample x n=true ∧ Fired (Tower.Sentry.flip (run x (test n)) 4) := by
  intro x
  have g : ¬Watched.alarm.eventually x := Canal.absent (n:=0) (locked a)
  have h : Armed x := ⟨Canal.lower 0 0 (payload a true),fun _ _ e=>g ⟨_,e⟩⟩
  have p := Sound.quiet h.1 g
  exact ⟨h,p,fun n=>⟨(characterize h).2.2.mp p n,(always h p n).2⟩⟩

theorem verdict (b : Bool) :
    let x := code.row (tape a b)
    (alarmBit.eventually x ↔ halts a b) ∧
    (Failed x ↔ halts a b) ∧
    (Rings x ↔ ¬halts a b) := by
  dsimp only
  rw [encoded,decision]
  cases b with
  | false =>
    have h := (deliver a).2.2.2.2
    exact ⟨iff_of_true ⟨_,h.first.1⟩ rfl,iff_of_true h.failed rfl,
      iff_of_false (fun p=>p.safe.2 h.failed) (by simp)⟩
  | true =>
    have h := (ongoing a).2.1
    exact ⟨iff_of_false h.safe.1 (by decide),iff_of_false h.safe.2 (by decide),
      iff_of_true h (by decide)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
