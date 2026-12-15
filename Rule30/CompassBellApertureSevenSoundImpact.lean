import Rule30.CompassBellApertureSevenSoundOscillator
import Rule30.CompassBellApertureSevenSoundQueue

/-! The real written tap controls a phase break after arbitrarily many
cycles. In a separate diagnostic, restoring only its other value keeps
the oscillator in phase forever. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass
open Queue.Tower (trial identity)
open Queue.Tower.Sentry

def altered (n m : Nat) (v : Bool) :=
  trial (run (masked n m true) 196) (site m) v

theorem original (n m : Nat) : altered n m false=run (masked n m true) 196 := by
  have h : run (masked n m true) 196 (site m)=false := (guard n m true).generated.2.2.2
  rw [altered,←h,identity]

theorem near (n m : Nat) : Quiet (masked n m true) 196 := by
  by_cases l : m≤n
  · rw [openGate l]
    exact fun i e => before m true i (by unfold arrival;omega)
  exact fun i _ a => blocked (by omega) true ⟨i,a⟩

private theorem lock {n m : Nat} (l : n<m) (v : Bool) :
    ¬alarm.eventually (altered n m v) := by
  have h (t : Nat) : Canal.Locked (run (masked n m true) t) (post n) (7+t) := by
    induction t with
    | zero => exact closed l true
    | succ t ih => exact ih.step.2
  obtain ⟨a,b,c,g⟩ := h 196
  have e : Canal.Locked (altered n m v) (post n) (7+196) := by
    refine ⟨?_,b,c,?_⟩
    · intro i
      rw [altered,trial,if_neg (by rw [offset];unfold site Canal.site;omega),a]
    intro i r
    rw [altered,trial,if_neg (by rw [offset];unfold site Canal.site;omega)]
    exact g i r
  exact Canal.absent e.forever

theorem noBreak (n m : Nat) (v : Bool) (h : ¬(v=false ∧ m≤n)) :
    ∀ i,face (run (altered n m v) i)=beat (196+i) := by
  have g : ¬alarm.eventually (altered n m v) := by
    by_cases l : m≤n
    · have a : v=true := by cases v <;> simp_all
      rw [a,altered,openGate l]
      exact suppressed none m (fun _ e => by contradiction)
    exact lock (by omega) v
  have p : Canal.Lower (altered n m v) 0 196 := by
    intro i
    rw [altered,trial,if_neg (by have := positive m;omega)]
    exact (near n m).lower (mounted n m true) _
  have a (i : Nat) : Canal.Lower (run (altered n m v) i) 0 (196+i) := by
    induction i with
    | zero => exact p
    | succ i ih => exact ih.next (fun q => g ⟨i,(Canal.atZero _).mpr q⟩)
  exact fun i => normal (a i)

theorem diagnostic (n m : Nat) (v : Bool) :
    alarmBit.eventually (altered n m v) ↔ v=false ∧ m≤n := by
  by_cases h : v=false ∧ m≤n
  · rw [iff_true_intro h,iff_true,h.1,original]
    have f := outcome n m true
    rw [if_pos ⟨rfl,h.2⟩] at f
    refine ⟨arrival m+1-196,?_⟩
    rw [←run_add,Nat.add_sub_of_le (by unfold arrival;omega : 196≤arrival m+1)]
    exact f.first.1
  exact iff_of_false (fun ⟨i,p⟩ => ordinary _ ((noBreak n m v h i).symm.trans
    ((alarmBit_iff _).mp p))) h

theorem physicalAlarm (n m : Nat) (b : Bool) :
    (alarmBit.eventually (masked n m b) ↔ FirstMark.marked [b] ∧ m≤n) ∧
    (Failed (masked n m b) ↔
      (∃ t,(guard n m b).clock.Report 2 (Queue.data FirstMark.prog).length 1 t 0) ∧ m≤n) := by
  rw [←(guard n m b).reader,source]
  exact guarded n m b

end Rule30.Watched.Control.Seven.Edge.Sound
