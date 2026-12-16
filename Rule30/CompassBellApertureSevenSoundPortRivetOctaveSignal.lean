import Rule30.CompassBellApertureSevenSoundPortRivetOctaveResult

/-! Every data bit affects source exhaustion. A fixed local
alarm first fires at the displayed empty command. The final
singleton is causally necessary. The upper copy supplies only
the separate tape displays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

variable {w : Word} {k : Nat}

theorem solve (w : Word) :
    Aligned (board w) w ∧
    (Sound.alarmBit.eventually (board w) ↔ halt w) ∧
    ((∃t,Meter.Thirteen.alarm (run (board w)) t) ↔ halt w) ∧
    (halt w ↔ w.count true%2=1) := by
  have a := compile (initial w)
  exact ⟨aligned w,a.1,a.2,by rw [outcome,Rail.odd,decide_eq_true_eq]⟩

theorem timing (h : halt w) :
    let y:=run (board w)
    let m:=w.length
    index w (endSlot m)=finish w ∧
    (∀i<finish w,¬CTS.halted (current w i)) ∧
    (∀j<endSlot m,view y m j≠[]) ∧
    view y m (endSlot m)=[] ∧
    time m (endSlot m)=first m ∧
    Pin.Ring y (submit m) 0 := by
  have g := (outcome _).mp h
  have e := endIndex w 0
  rw [Nat.add_zero,Nat.add_zero] at e
  have v := activation (initial w)
  rw [g] at v
  refine ⟨e,(terminal g).2,?_,empty g,(finalAt _).2.2,v⟩
  intro j l
  rw [aligned w j (.inl (by omega))]
  exact early w (earlyIndex l)

theorem quietClock (h : ¬halt w) :
    Pin.Rest (run (board w)) ∧ (∀k,¬CTS.halted (current w k)) ∧
      (∀k,view (run (board w)) w.length k≠[]) := by
  have a := Bool.eq_false_iff.mpr (fun g=>h ((outcome w).mpr g))
  have v := activation (initial w)
  rw [a] at v
  refine ⟨v,immortal a,?_⟩
  intro k
  rw [aligned _ _ (.inr a)]
  exact immortal a _

theorem unbounded (N : Nat) :
    ∃w : Word,N<w.length ∧ N<signal w ∧ N<decideAt w.length ∧
      N<first w.length ∧ halt w ∧ ¬halt (switch w N) ∧
      Pin.Ring (run (board w)) (submit w.length) 0 ∧
      Pin.Rest (run (board (switch w N))) := by
  let w : Word := List.replicate N false++[true]
  have l : N<w.length := by simp [w]
  have e : Rail.odd w=true := by simp [w,Rail.odd,List.count_append,List.count_replicate]
  have h := (outcome _).mpr e
  have z : ¬halt (switch w N) := by rw [outcome,(switched l).2,e];decide
  exact ⟨w,l,by unfold signal batch start;omega,by unfold decideAt;omega,by rw [stamp];omega,h,z,
    (timing h).2.2.2.2.2,(quietClock z).1⟩

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
