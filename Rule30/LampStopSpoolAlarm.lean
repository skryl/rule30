import Rule30.LampStopSpoolRibbon
import Rule30.TrackSpoolCrossRead

/-!
A physical cross-lane carry controls the stationary alarm. The useful
lanes stay on the original Rule 30 orbit, including every full return.
An extra constant lane routes their final phase to the leftward relay.
At each length every choice of letters shares one date and one geometry.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound hiding lower time
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {x : Row} {s r d : Nat} {z : Int} {p : Bool} {bs : Word}

def even (bs : Word) := decide (bs.count false%2=0)

theorem finish (bs : Word) (h : Live x s z p r (bs++[true])) (n : Nat) :
    Live x s (z-↑(pitch r*bs.length)) (TrackSpool.Depth.scan n p bs).1 r [true] := by
  induction bs generalizing z p with
  | nil => simpa [TrackSpool.Depth.scan] using h
  | cons b bs ih =>
    have e : next p b=if b then p else !p := rfl
    have u := ih (pass h).1
    rw [e] at u
    rw [TrackSpool.Depth.scan,List.length_cons,Nat.mul_succ,Int.natCast_add,
      show z-(↑(pitch r*bs.length)+↑(pitch r))=lower z r-↑(pitch r*bs.length)
        by unfold lower;omega]
    exact u

theorem phase (n : Nat) (bs : Word) : (TrackSpool.Depth.scan n true bs).1=even bs := by
  rw [TrackSpool.Depth.carry,even]
  by_cases a : bs.count false%2=0
  · rw [decide_eq_true a,decide_eq_false (by omega)];rfl
  rw [decide_eq_false a,decide_eq_true (by omega)];rfl

theorem finalLane (r d : Nat) (bs : Word) (l : order r bs≤d) :
    Live (template r d bs) (time d) (edge r d bs-↑(pitch r*bs.length))
      (even bs) r [true] := by
  obtain ⟨h,f⟩ := original r d bs
  have v := activate h f (d:=d) (by rw [List.length_append];exact l)
  rw [←phase 0 bs]
  exact finish bs v 0

private theorem output (h : Live x s z p r [true]) :
    raw x s (start z r-34)=p := by
  have e := look x s (start z r) 35 34 (by decide)
  rw [(parts h).1] at e
  have a : (localWord p true)[34]?=some p := by cases p <;> decide +kernel
  rw [a] at e
  exact Option.some.inj e.symm

theorem launch (r d : Nat) (bs : Word) (l : order r bs≤d) :
    signal (time d) (template r d bs)=even bs := by
  have u := output (finalLane r d bs l)
  rw [tap] at u
  exact u

theorem arrival (r d : Nat) (bs : Word) (l : order r bs≤d) :
    Shell.At (board r d bs) (time d) 0 (even bs) := by
  rw [←launch r d bs l]
  exact loaded _ _

theorem verdict (r d : Nat) (bs : Word) (l : order r bs≤d) :
    alarmBit.eventually (board r d bs) ↔ bs.count false%2=0 := by
  rw [(Shell.verdict (arrival r d bs l)).1,even,decide_eq_true_eq]

theorem date (r d : Nat) (bs : Word) (l : order r bs≤d) :
    (bs.count false%2=0 → Break (board r d bs) (130*time d+961)) ∧
    (bs.count false%2=1 → Rings (board r d bs)) := by
  have h := exact (launch r d bs l)
  exact ⟨fun e => h.1 (decide_eq_true e),fun e => h.2 (decide_eq_false (by omega))⟩

/-- The physical tape, carry inspection, clock failure and detector
all refer to one unmodified, finite-patch input. -/
theorem fixed (r extra : Nat) (bs : Word) :
    let x := (code r extra).row bs
    let d := order r bs+extra
    Live x (time d) (edge r d bs) true r bs ∧
    run x (time d) (mouth (time d))=even bs ∧
    (alarmBit.eventually x ↔ bs.count false%2=0) ∧
    (Failed x ↔ bs.count false%2=0) ∧
    (bs.count false%2=0 → Break x (130*time d+961)) ∧
    (bs.count false%2=1 → Rings x) := by
  let d := order r bs+extra
  have l : order r bs≤d := Nat.le_add_right _ _
  have h := arrival r d bs l
  have q := (Shell.verdict h).2
  rw [even,decide_eq_true_eq] at q
  rw [installed]
  exact ⟨active r d bs l,h.2,verdict r d bs l,q,date r d bs l⟩

end Rule30.LampStop.Spool
