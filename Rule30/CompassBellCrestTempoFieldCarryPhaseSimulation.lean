import Rule30.CompassQueueFlareVerdict
import Rule30.CompassBellCrestTempoFieldCarryPhaseCoverage

/-! A source-step simulation. On the live growing miss branch its
relation continues globally after the last local probe. The local
phase and head assertion covers the occupied generated commands
between the original pass and that probe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def current (w : Word) (i : Nat) := parity w=true → i≤probe w

theorem spatial (w : Word) (h : parity w=true) :
    Flare.first (seed w) (deadline w+1) := by
  have q := armed (physical w).finish
  exact (Column.Heartbeat.first_miss q).mp ((alarm w _).mpr ⟨(marked w).mpr h,rfl⟩)

theorem silent (w : Word) (h : parity w=false) : ¬rings (seed w) := by
  have g := (physical w).finish
  have p : run (seed w) (1668*(deck w).length) (Key.tap (station (deck w).length))=false := by
    have z := g.2
    rw [answer,h] at z
    exact z
  rw [Key.exact (Key.starting (base g)) g.1,time,p]
  decide

theorem before (w : Word) (i : Nat) (l : i≤deadline w) :
    ¬Prefix.alarm.fires (run (seed w) i) := by
  rw [Prefix.fires]
  cases h : parity w
  · exact fun z => silent w h ⟨i,z⟩
  exact (spatial w h).2 i (by omega)

theorem markAt (w : Word) (i : Nat) (h : current w i) :
    target.marked (go (start w) i) ↔ parity w=true ∧ i=probe w := by
  constructor
  · intro y
    have a : parity w=true := (marked w).mp ⟨i,y⟩
    have r := h a
    by_cases e : i=probe w
    · exact ⟨a,e⟩
    exact False.elim ((checkPath w).2 i (by omega) y)
  rintro ⟨a,rfl⟩
  exact (firstMark w a).1

theorem nextStep (w : Word) (i : Nat) : go (start w) (i+1)=CTS.next (go (start w) i) := by
  rw [plus]
  rfl

def sim : Simulation (@CTS.next program) target.marked Prefix.alarm where
  Rel s x := ∃w i,current w i ∧ s=go (start w) i ∧ x=scene w i
  finish := by
    rintro _ _ ⟨w,i,h,rfl,rfl⟩ m
    obtain ⟨p,rfl⟩ := (markAt w i h).mp m
    refine ⟨deadline w+1-stamp w (probe w),?_⟩
    rw [Prefix.fires,scene,←run_add,Nat.add_sub_of_le (by have := beforeDeadline w;omega)]
    exact (spatial w p).1
  advance := by
    rintro _ _ ⟨w,i,h,rfl,rfl⟩ m
    have r := succession w i
    have q : current w (i+1) := by
      intro g
      have l := h g
      have e : i≠probe w := fun e => m ((markAt w i h).mpr ⟨g,e⟩)
      omega
    refine ⟨stamp w (i+1)-stamp w i,by omega,⟨w,i+1,q,(nextStep _ _).symm,?_⟩,?_⟩
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro j u
    rw [scene,←run_add]
    cases e : parity w
    · rw [Prefix.fires]
      exact fun z => silent w e ⟨_,z⟩
    apply before
    have a := q e
    have b : stamp w (i+1)≤stamp w (probe w) := by
      rcases Nat.eq_or_lt_of_le a with f|f
      · exact Nat.le_of_eq (congrArg (stamp w) f)
      exact Nat.le_of_lt (increasing w f)
    have := beforeDeadline w
    omega

theorem init (w : Word) : sim.Rel (CTS.initial program (input w)) (seed w) :=
  ⟨w,0,fun _ => Nat.zero_le _,rfl,(starts w).symm⟩

theorem exactAlarm (w : Word) :
    Prefix.alarm.eventually (seed w) ↔ Halts CTS.next target.marked (start w) :=
  (sim.correct (init w)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
