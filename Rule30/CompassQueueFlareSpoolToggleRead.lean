import Rule30.CompassQueueFlareSpoolToggleTime

/-! Every decoded state is accounted for. Every transition uses the same ordinary two-appendant tag operation except the step into the chosen intervention. -/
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

def spliced (n : Nat) (b : Bool) (s j : Nat) :=
  source n (if j+1<2*s then b else !b) j

theorem trajectory (u : s≤limit n) (l : allowed n (!b) j) :
    sample (edited n b s) n j=spliced n b s j := by
  by_cases a : openAt n (!b) (j/2)
  · by_cases e : j%2=0
    · rw [show j=2*(j/2) by omega,sample,time_pair u a,spliced]
      split
      · rw [intact_view _ _ _ (by unfold start testAt;omega)]
        exact (sync n b).low (.inl (by omega)) (by omega)
      exact (aligned u b).low a (by omega)
    rw [show j=2*(j/2)+1 by omega,sample,time_single u a,spliced]
    split
    · rw [intact_view _ _ _ (by unfold testAt;omega)]
      exact (sync n b).high (.inl (by omega)) (by omega)
    exact (aligned u b).high a (by omega)
  have d : b=false := by cases b;rfl;exact False.elim (a (.inr rfl))
  subst b
  have w : ¬j/2<limit n := fun h => a (.inl h)
  have h : j=2*limit n := by
    have o := l.resolve_right (by decide);omega
  rw [h,sample,time_empty u,spliced,if_neg (by omega)]
  exact (aligned u false).empty

theorem stopped_once (u : s≤limit n) :
    let f := edited n false s
    First (fun j => CTS.halted (sample f n j)) (2*limit n) ∧
    First (double (line0 f)) (contact f (2*limit n)) := by
  dsimp only
  rw [time_empty u]
  refine ⟨⟨?_,?_⟩,((aligned u false).stop rfl).first⟩
  · dsimp only
    rw [trajectory u (.inl (Nat.le_refl _)),spliced,if_neg (by omega),Bool.not_false,done]
    rfl
  intro i l
  dsimp only
  rw [trajectory u (.inl (by omega : i≤2*limit n)),spliced]
  exact active (.inl l)

theorem productive (u : s≤limit n) (j : Nat) :
    let f := edited n true s
    ¬CTS.halted (sample f n j) ∧ ¬double (line0 f) j := by
  dsimp only
  rw [trajectory u (.inr rfl : allowed n (!true) j),spliced]
  refine ⟨?_,((aligned u true).go rfl).absent _⟩
  split
  · exact active (.inl (by omega))
  exact active (.inr rfl)

theorem proceed (u : s≤limit n) (l : allowed n (!b) (j+1)) (a : j+2≠2*s) :
    Next (sample (edited n b s) n j) (sample (edited n b s) n (j+1)) := by
  rw [trajectory u (l.imp_left (by omega)),trajectory u l,spliced,spliced,
    show (if j+1+1<2*s then b else !b)=(if j+1<2*s then b else !b) by split <;> split <;> first | rfl | omega,succ]
  refine ⟨?_,rfl⟩
  split
  · exact active (.inl (by omega))
  exact active (l.imp_left (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle
