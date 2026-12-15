import Rule30.ForwardLoomRecordPulse

/-! The physical history along any prefix of the record.
The gate correction and the full guard are included. -/
namespace Rule30.ForwardLoom.Balance.Station
open Weave (Script score wait)
open Scale (expand)

variable (s : Station) (e : Nat)

def sectionOf (u : Script) := Escort.guard s.reserve (Escort.adjust s.sense u)
def reach (u : Script) (b : Bool) :=
  Weave.base (expand (s.sectionOf u))+918*(s.reserve+score u b)+wait (Weave.value u b)

theorem history (u v : Script) (a : s.work=u++v) :
    Pulse (run (s.start e) s.ticks) (Scale.start s.tape) (s.sectionOf u)
      (s.reach u (s.answer e)) (Weave.value u (s.answer e)) := by
  have g (n : Nat) (w : Script) :
      Escort.guard n (w++v)=Escort.guard n w++v ∧
      Weave.value (Escort.guard n w) (s.sample e)=Weave.value w (s.sample e) := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n h =>
      rw [Escort.guard,Escort.guard,h.1]
      exact ⟨rfl,h.2⟩
  have f : s.tape=s.sectionOf u++v := by
    rw [tape,Escort.Gate.program,a,sectionOf,←(g s.reserve _).1]
    unfold Escort.adjust
    split <;> rfl
  have b : Weave.value (s.sectionOf u) (s.sample e)=Weave.value u (s.answer e) := by
    rw [sectionOf,(g _ _).2,Escort.Gate.answer]
    cases s.sense <;> cases s.sample e <;> rfl
  have q := Balance.pulse (s.installed e) (s.contact e) f
  rw [b,sectionOf,(Escort.balance ..).1,Escort.adjust_score] at q
  exact q

end Rule30.ForwardLoom.Balance.Station

namespace Rule30.SparseTag.Record
open ForwardLoom.Balance (Station scan record footer Pulse)
open ForwardLoom.Weave (value)

def part (u : Bits) := some true::ForwardLoom.Balance.scan u

theorem history (u v : Bits) (b : Bool) :
    let s := station (u++v) (age (u++v))
    Pulse (run (start (u++v) (age (u++v)) b) s.ticks)
      (ForwardLoom.Scale.start s.tape) (s.sectionOf (part u))
      (s.reach (part u) b) (ForwardLoom.Weave.value (ForwardLoom.Balance.scan u) b) := by
  dsimp only
  let s := station (u++v) (age (u++v))
  have a : s.work=part u++(ForwardLoom.Balance.scan v++footer (u++v)) := by
    change record (u++v)=_
    simp [record,part,ForwardLoom.Balance.scan,List.flatMap_append,List.append_assoc]
  have h := s.history (entry (u++v) b) _ _ a
  rw [show s.answer (entry (u++v) b)=b from receives (u++v) b] at h
  exact h

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)

theorem accumulator (u : Bits) (b : Bool) :
    (ForwardLoom.Weave.score (part u) b:Int)-2*↑u.length=
      ↑b.toNat+2*ForwardLoom.Balance.signed (ForwardLoom.Weave.value
        (ForwardLoom.Balance.scan u) b) (rank (false::u)) := by
  have f := ForwardLoom.Balance.tally u b
  rw [record,ForwardLoom.Weave.score,ForwardLoom.Weave.update,ForwardLoom.Balance.add,
    ForwardLoom.Balance.emptyFooter,Nat.add_zero] at f
  rw [part,ForwardLoom.Weave.score,ForwardLoom.Weave.update]
  exact f

end Rule30.SparseTag.Record
