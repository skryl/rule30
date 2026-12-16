import Rule30.CompassQueueFlareSpoolToggleLock

/-! The original and edited paths use the same physical contact scheduler. It needs no edit time, location or polarity. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

open Drift.Scan.Switch (pulse caught joins stopped silent fired)

variable {n s p r j t : Nat} {b : Bool}

def edited (n : Nat) (b : Bool) (s : Nat) := test (limit n) b s

theorem intact (l : t<testAt s) : edited n b s t=path n b t := by
  rw [edited,test,watch,if_pos l]
  rfl

theorem intact_view (n j : Nat) (b : Bool) (l : t<testAt s) :
    observe (edited n b s) n j t=observe (path n b) n j t := by
  simp only [observe,line0,intact l,intact (by omega : t-1<testAt s),
    intact (by omega : t-24<testAt s)]

theorem timing (u : s≤limit n) (a : 0<r) (l : relevant (limit n) (!b) r) :
    testAt r + delay (edited n b s) (testAt r)=
      if (!b) && decide (limit n=r) then date (limit n) else start (r+1) := by
  by_cases e : s≤r
  · exact (aligned u b).after_second a e l
  have v : delay (edited n b s) (testAt r)=delay (path n b) (testAt r) := by
    simp only [delay,line0,intact (by unfold testAt;omega : testAt r<testAt s),
      intact (by unfold testAt;omega : testAt r-24<testAt s)]
  rw [v,(sync n b).after_second a (Nat.zero_le _) (.inl (by omega))]
  simp [show limit n≠r by omega]

theorem time_pair (u : s≤limit n) (l : openAt n (!b) p) :
    contact (edited n b s) (2*p)=start (p+1) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have e : relevant (limit n) (!b) (p+1) := l.imp_left (by omega)
    have a : ¬((!b) && decide (limit n=p+1))=true := by
      rw [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨g,h⟩
      have d := l.resolve_right (by rw [g];decide)
      omega
    rw [show 2*(p+1)=2*p+1+1 by omega,contact,contact,ih (l.imp_left (by omega)),
      edited,(aligned u b).after_start e,←edited,timing u (by omega : 0<p+1) e,if_neg a]

theorem time_single (u : s≤limit n) (l : openAt n (!b) p) :
    contact (edited n b s) (2*p+1)=testAt (p+1) := by
  rw [contact,time_pair u l]
  exact (aligned u b).after_start (l.imp_left (by omega))

theorem time_empty (u : s≤limit n) :
    contact (edited n false s) (2*limit n)=date (limit n) := by
  have p : openAt n (!false) (limit n-1) := .inl (by unfold limit;omega)
  rw [show 2*limit n=2*(limit n-1)+1+1 by unfold limit;omega,contact,time_single u p,
    show limit n-1+1=limit n by unfold limit;omega,
    timing u (by unfold limit;omega : 0<limit n) (.inl (Nat.le_refl _)),if_pos (by simp)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle
