import Rule30.CompassBellCrestTempoFieldCarryHeadsNext

/-! Source steps are globally identifiable from the ordinary row.
The growing miss branch remains in the relation after the probe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity)

def current (w : Word) (i : Nat) := parity w=true → i≤probe w

theorem spatial (w : Word) (h : parity w=true) :
    Flare.first (seed w) (deadline w+1) := by
  exact Phase.spatial (prep w) (by rw [answer];exact h)

theorem silent (w : Word) (h : parity w=false) : ¬rings (seed w) :=
  Phase.silent (prep w) (by rw [answer];exact h)

theorem before (w : Word) (i : Nat) (l : i≤deadline w) :
    ¬Prefix.alarm.fires (run (seed w) i) := Phase.before (prep w) i l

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

theorem unpack (w v : Word) (h : prep w=prep v) : w=v := by
  have g := congrArg List.length h
  simp only [prep,List.length_append,warm,z,List.length_replicate] at g
  rw [prep,prep,warm,warm,show w.length=v.length by omega] at h
  exact List.append_cancel_left h

theorem functional {s r : Entry} {x : Row} (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨w,i,_,rfl,rfl⟩
  rcases g with ⟨v,j,_,rfl,e⟩
  unfold scene seed at e
  obtain ⟨p,f⟩ := Phase.distinct e
  obtain rfl := unpack w v p
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := increasing w l;omega
  · rw [l]
  have := increasing w l
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
