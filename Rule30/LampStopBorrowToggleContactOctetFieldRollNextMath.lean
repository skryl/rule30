import Rule30.LampStopBorrowToggleWriteCompare
import Rule30.LampStopBorrowToggleContactOctetFieldRollNextScript

/-!
The fallback may compare words of any width or test an
addition overflow. Both phases use the very same detector.
The later event requires the actual accumulated carry.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

open Write.Arithmetic

variable {w a b : Nat}

theorem fallback (c : Bool) (k : Nat) (sub s : Bool) (p : a<2^w) (q : b<2^w) (t : Nat) :
    alarm (Rule30.run (stage c k (Write.Arithmetic.check sub w a b) s c c) t) ↔
      t=call c k w ∧ flag sub w a b s := by
  unfold stage
  by_cases l : t<date c k+81
  · apply iff_of_false (gap c k (s:=s) (face_sites _ _) l)
    rintro ⟨d,_⟩
    unfold call at d
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have h := transferred c k (Write.Finite.install (Write.Arithmetic.check sub w a b) s)
  rw [run_add,finiteAlarm h,call,
    show (date c k+81+r=date c k+81+(288*w+96)) ↔ r=288*w+96 by omega]
  have e := Write.Arithmetic.exact_time h p q r
  rw [Write.Finite.exact_time h] at e
  simp only [shiftedRun,shift,show (-19:Int)+80=61 by decide] at e
  exact e

theorem arithmetic (c : Bool) (k : Nat) (sub s x y : Bool) (p : a<2^w) (q : b<2^w) :
    rings (stage c k (Write.Arithmetic.check sub w a b) s x y) ↔ pick c x y=false ∨ flag sub w a b s := by
  by_cases h : pick c x y=false
  · exact iff_of_true ⟨_,(selectedFirst c k _ x y h).1⟩ (Or.inl h)
  have e : x=c ∧ y=c := by unfold pick at h;simpa using h
  rw [or_iff_right h,e.1,e.2]
  constructor
  · rintro ⟨t,a⟩
    exact ((fallback c k sub s p q t).mp a).2
  exact fun g=>⟨_,(fallback c k sub s p q _).mpr ⟨rfl,g⟩⟩

theorem comparison (k : Nat) (x y : Bool) (p : a<2^w) (q : b<2^w) :
    rings (stage false k (Write.Arithmetic.check true w a b) false x y) ↔ (x || y)=true ∨ a<b := by
  rw [arithmetic false k true false x y p q]
  have g : pick false x y=false ↔ (x || y)=true := by cases x <;> cases y <;> decide
  rw [g]
  rfl

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
