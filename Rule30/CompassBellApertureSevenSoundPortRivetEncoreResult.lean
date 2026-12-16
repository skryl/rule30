import Rule30.CompassBellApertureSevenSoundPortRivetEncoreGate

/-! Positive row, two deliveries. The two diagnostic bits are
the pass levels of the tick 124 relay and the tick 882 launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Encore
open Reprise.Compact (root program target)

variable (n : Nat)

def movie (a b : Bool) :=
  if a then (if b then run (bare n) else later n)
  else (if b then miss n else both n)

theorem delivery (a b : Bool) :
    movie n a b 124 (gate n)=a ∧
    movie n a b 882 (child n)=b ∧
    ((∃t,Sound.alarmBit.fires (movie n a b t)) ↔ (a || b)=true) := by
  have x := (causal n).1
  have y : run (bare n) 882 (child n)=true := (contacts n true).2.2
  have z : miss n 882 (child n)=true := by
    have h := (preserved n).2
    rw [(taps n true).2.2,show (if true then 0 else 5 : Nat)=0 from rfl,
      Int.natCast_zero,Int.add_zero] at h
    exact h
  have a0 : miss n 124 (gate n)=false := by
    rw [(firstLost n).2,Sentry.flip,Tower.trial,if_pos rfl,x]
    rfl
  cases a <;> cases b <;> simp only [movie,Bool.false_eq_true,if_false,if_true]
  · have lostFirst : both n 124 (gate n)=false := by rw [both,Reprise.Compact.change,if_pos (show 124<882 by decide),a0]
    refine ⟨lostFirst,?_,iff_of_false (fun ⟨i,h⟩=>(lost n i).silent h) Bool.false_ne_true⟩
    change both n 882 (child n)=false
    rw [(points n).2.2,Sentry.flip,Tower.trial,if_pos rfl,z]
    rfl
  · exact ⟨a0,z,iff_of_true ⟨_,(fallback n).first.1⟩ rfl⟩
  · have passFirst : later n 124 (gate n)=true := by rw [later,Reprise.Compact.change,if_pos (show 124<882 by decide),x]
    refine ⟨passFirst,?_,iff_of_true ⟨_,(unaffected n).first.1⟩ rfl⟩
    change later n 882 (child n)=false
    rw [(points n).2.1,Sentry.flip,Tower.trial,if_pos rfl,y]
    rfl
  exact ⟨x,y,iff_of_true ⟨_,(full n).first.1⟩ rfl⟩

theorem rearmed (b : Bool) (j : Nat) (l : b=true → 13*j+4<124778+1677*n) :
    Reprise.Miss (run (row n b) (13*j)) := by
  induction j with
  | zero =>
    have a := Fork.westward (finite n b).1 (13*(n+1)-1)
    rw [show 533*↑(n+1:Nat)-(41:Int)*↑(13*(n+1)-1:Nat)=41 by omega] at a
    have g := (Reef.normal (a.phase (by omega))).toReady
    apply Reprise.miss g
    apply Bool.eq_false_iff.mpr
    intro e
    have p := g.report.alarm.mpr e
    cases b
    · exact (negative n _).silent p
    exact ((full n).before _ (by omega)).silent p
  | succ j ih =>
    have a := (ih (fun e=>by have := l e;omega)).renew.toReady
    rw [←run_add,←Nat.mul_succ] at a
    apply Reprise.miss a
    apply Bool.eq_false_iff.mpr
    intro e
    have p := a.report.alarm.mpr e
    rw [←run_add] at p
    cases b
    · exact (negative n _).silent p
    exact ((full n).before _ (l rfl)).silent p

theorem sound (b : Bool) :
    Sound.alarmBit.eventually (row n b) ↔
      Halts CTS.next Reprise.Compact.target.marked (CTS.initial program [b]) := by
  rw [Reprise.Compact.marked]
  cases b
  · exact iff_of_false (fun ⟨i,h⟩=>(negative n i).silent h) Bool.false_ne_true
  exact iff_of_true ⟨_,(full n).first.1⟩ rfl

end Encore

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
