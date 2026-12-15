import Rule30.ForwardLoomRecordTrace

/-! The same simulation applies to the arbitrary single record
and to the length-only strobe on the two-arm family. -/
namespace Rule30.SparseTag.Record
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open ForwardLoom.Scale (detector)
open Focus.Path (state)

variable (xs : Bits) (b : Bool)

theorem perpetual (h : rank (false::xs)=0) (i : Nat) :
    ¬CTS.halted (state program (raw xs false) i) := by
  by_cases l : i<size xs
  · exact valid xs false i (by unfold index;omega)
  rw [state,show i=size xs+(i-size xs) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (state program (raw xs false) (size xs)) _)
  rw [writes,show line xs false=book [false::xs] by simp [book,line,Duel.tag,closed,letters]]
  exact History.rewrites _ h _

theorem steady (i : Nat) (a : Couple.Path target (raw xs b) i) :
    ¬CTS.halted (state program (raw xs b) i) := by
  by_cases h : rank (false::xs)≠0 ∨ b=true
  · obtain ⟨j,e⟩ := (source ..).mpr h
    intro f
    by_cases l : j<i
    · exact (a _ l).2 e
    rw [show j=i+(j-i) by omega,Focus.Path.plus] at e
    exact silent (p:=target) f _ e
  have g : rank (false::xs)=0 := Classical.byContradiction fun z => h (.inl z)
  have r : b=false := Bool.eq_false_iff.mpr (fun z => h (.inr z))
  rw [r]
  exact perpetual _ g _

theorem trace (f : Bits → Nat) (a : detector.eventually ((code f).row (raw xs b)) ↔
    Reaches (CTS.initial program (raw xs b))) : Trace (raw xs b) (clock xs (f xs) b) := by
  rw [encoded] at a
  refine ⟨loaded ..,rfl,rfl,steady _ _,?_,a⟩
  intro t l
  rw [length] at l
  apply (contact xs (f xs) b).2.2.2
  have g : Duel.budget (size xs)≤(station xs (f xs)).reserve := Nat.le_max_left _ _
  omega

theorem initialized :
    simulation.Rel (CTS.initial program (raw xs b)) ((code age).row (raw xs b)) := by
  rw [encoded,←(contact xs (age xs) b).1]
  exact (trace xs b age (detects xs b)).initial

theorem uniformStart (m n : Nat) :
    simulation.Rel (CTS.initial program (Duel.raw m n b)) ((code common).row (Duel.raw m n b)) := by
  rw [show Duel.raw m n b=raw (Duel.terms m n) b from rfl,encoded,←(contact (Duel.terms m n) (common (Duel.terms m n)) b).1]
  exact (trace (Duel.terms m n) b common (uniform m n b)).initial

end Rule30.SparseTag.Record
