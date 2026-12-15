import Rule30.CompassBellApertureSevenSoundInterval

/-! The same source step that reads the first marked head is the
step during which the alarm occurs. All earlier command intervals,
including all their intermediate physical ticks, are silent. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Pair
open Rotor.Front.Pair.Compass.Queue
open Flare
open Focus.Path (elapsed seed)

variable (q : Pair) {b : Bool} {i : Nat}

theorem rises (h : q.Live b i) : q.start b i<q.start b (i+1) := by
  obtain ⟨_,_,u,l,_,e,_⟩ := q.moving b h
  rw [start,start,stamp,stamp,←e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (seed q.prog).positive

theorem bound (h : q.Live true i) : q.start true i≤q.time := by
  rw [←q.markedTime]
  rcases Nat.lt_or_eq_of_le (h rfl) with l|rfl
  · have a := q.active true (i:=q.index) (fun _ => Nat.le_refl _)
    exact Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left
      (Focus.Path.earlier (q.loaded true) (w:=q.raw true) rfl (fun j g => a j (by omega)) l)
      (seed q.prog).positive)
  exact Nat.le_refl _

theorem nextLive (h : q.Live b i) (g : ¬q.plan.marked (q.tape b i)) : q.Live b (i+1) := by
  intro e
  subst b
  have l := h rfl
  have m : i≠q.index := fun p => g (p.symm ▸ q.marked)
  omega

theorem last (h : q.Live b i) (g : q.plan.marked (q.tape b i)) : b=true ∧ i=q.index := by
  cases b
  · exact False.elim ((q.sustained (i+1) i (by omega)).2 g)
  exact ⟨rfl,Nat.le_antisymm (h rfl) (Nat.le_of_not_lt fun l => (q.before i l).2 g)⟩

theorem phase (h : q.Live b i) {t : Nat} (l : t≤q.start b i) :
    face (run (q.physical b) t)=beat t := by
  cases b
  · exact Shell.silent (q.entered false) t
  have a := Shell.untouched (q.entered true)
  have u := q.bound h
  exact normal (Quiet.lower (s:=q.physical true) (t:=t)
    (fun j g => a j (by omega)) (Shell.start (q.entered true)))

theorem during (h : q.Live b i) :
    q.plan.marked (q.tape b i) ↔
    ∃t,q.start b i<t ∧ t<q.start b (i+1) ∧ Break (q.physical b) t := by
  constructor
  · intro g
    obtain ⟨rfl,rfl⟩ := q.last h g
    obtain ⟨l,m,_⟩ := q.timer 0 (Nat.zero_le _)
    exact ⟨_,l,m,Shell.broken (q.entered true)⟩
  rintro ⟨t,_,l,g⟩
  exact Classical.byContradiction fun f =>
    ordinary _ ((q.phase (q.nextLive h f) (Nat.le_of_lt l)).symm.trans g.actual)

theorem command (h : q.Live b i) :
    let c := q.clock b
    c.RawReport (Fast.shape q.prog) q.plan.mark.val i 0 ↔
      ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧ alarmBit.fires (run c.x t) := by
  dsimp only
  rw [q.reports b h]
  constructor
  · intro g
    obtain ⟨t,a,l,z⟩ := (q.during h).mp g
    exact ⟨t,Nat.le_of_lt a,l,z.first.1⟩
  rintro ⟨_,_,l,g⟩
  exact Classical.byContradiction fun f =>
    ordinary _ ((q.phase (q.nextLive h f) (Nat.le_of_lt l)).symm.trans ((alarmBit_iff _).mp g))

def scene (b : Bool) (i : Nat) := run (q.physical b) (q.start b i)

inductive Rel : CTS.Config q.plan.prog → Row → Prop where
  | read (b : Bool) (i : Nat) (h : q.Live b i) : Rel (q.tape b i) (q.scene b i)

def sim : Simulation (@CTS.next q.plan.prog) q.plan.marked alarmBit where
  Rel := q.Rel
  finish := by
    intro s x r g
    cases r with
    | read b i h =>
      obtain ⟨t,l,_,a⟩ := (q.during h).mp g
      refine ⟨t-q.start b i,?_⟩
      rw [scene,←run_add,Nat.add_sub_of_le (by omega)]
      exact a.first.1
  advance := by
    intro s x r g
    cases r with
    | read b i h =>
      have p := q.rises h
      have z := q.nextLive h g
      refine ⟨q.start b (i+1)-q.start b i,by omega,?_,?_⟩
      · have e : CTS.next (q.tape b i)=q.tape b (i+1) := (Focus.Path.successor ..).symm
        rw [e,scene,←run_add,Nat.add_sub_of_le (by omega)]
        exact .read _ _ z
      intro j l f
      rw [scene,←run_add] at f
      exact ordinary _ ((q.phase z (t:=q.start b i+j) (by omega)).symm.trans ((alarmBit_iff _).mp f))

theorem init (b : Bool) : q.sim.Rel (CTS.initial q.plan.prog (q.raw b)) (q.physical b) := by
  have e : q.scene b 0=q.physical b := by
    simp [scene,start,stamp,elapsed,Focus.Path.state,iterateSource,CTS.initial,run]
  rw [←e]
  exact Rel.read b 0 (fun _ => Nat.zero_le _)

end Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Pair
