import Rule30.QuickStopQueueSource

/-! The raw moves and the stationary single occurrence give
one functional simulation relation on every input of length
at most two for this three-slot tag program. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry.Anchor.Runway (Tape tape take bits stop short)
open CTS (next halted)
open Rotor.Front.Pair.Compass.Pulse (Word)

def Visit (s : Tape) (i t : Nat) :=
  i≤stop s ∧ stamp s i≤t ∧
  (t=stamp s i ∨ (i=stop s ∧ hot s=false))

def Rel (c : CTS.Config program) (x : Row) :=
  ∃ s i t, Visit s i t ∧ c=current s i ∧ x=run (start s) t

variable {s : Tape} {i t : Nat} {c e : CTS.Config program} {x : Row}

theorem clear (h : Visit s i t) (u : Nat) (l : u<t) :
    ¬alarm.fires (run (start s) u) := by
  rw [exact]
  rintro ⟨g,rfl⟩
  have z := (boundary s).2.2 g
  unfold date at l
  have v : t=stamp s i := h.2.2.resolve_right (fun v => Bool.false_ne_true (v.2.symm.trans g))
  rcases Nat.lt_or_eq_of_le h.1 with q|q
  · have p := earlier s q (Nat.le_refl _)
    omega
  rw [q] at v
  omega

theorem finish (g : Rel c x) (f : target.marked c) : alarm.eventually x := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  have u : i=stop s :=
    Nat.le_antisymm h.1 (Nat.le_of_not_gt (fun z => (prior s z).2 f))
  subst i
  have l := (boundary s).1.mp f
  have e : stamp s (stop s)<date s := by
    have y := (boundary s).2.2 l
    unfold date;omega
  have d : t=stamp s (stop s) := h.2.2.resolve_right (fun v => Bool.false_ne_true (v.2.symm.trans l))
  refine ⟨date s-t,?_⟩
  rw [←run_add,Nat.add_sub_of_le (by omega),exact]
  exact ⟨l,rfl⟩

theorem advanceVisit (g : Rel c x) (f : ¬target.marked c) :
    ∃ k,0<k ∧ Rel (CTS.next c) (run x k) ∧ ∀ j<k,¬alarm.fires (run x j) := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  rcases Nat.lt_or_eq_of_le h.1 with v|rfl
  · have b : t=stamp s i := h.2.2.resolve_right (by omega)
    have z := earlier s (show i<i+1 by omega) v
    have a : Visit s (i+1) (stamp s (i+1)) := ⟨v,Nat.le_refl _,.inl rfl⟩
    refine ⟨stamp s (i+1)-t,by omega,?_,?_⟩
    · rw [←run_add,Nat.add_sub_of_le (by omega)]
      exact ⟨s,i+1,_,a,(Flare.Focus.Path.successor ..).symm,rfl⟩
    intro j l
    rw [←run_add]
    exact clear a _ (by omega)
  have m := boundary s
  have n : hot s=false := Bool.eq_false_iff.mpr (mt m.1.mpr f)
  have y : CTS.next (current s (stop s))=current s (stop s) := by
    rw [CTS.next,show (current s (stop s)).tape=[] from m.2.1.mpr n]
  have a : Visit s (stop s) (t+1) :=
    ⟨Nat.le_refl _,Nat.le_succ_of_le h.2.1,.inr ⟨rfl,n⟩⟩
  refine ⟨1,by decide,?_,?_⟩
  · rw [←run_add]
    exact ⟨s,_,_,a,y,rfl⟩
  intro j l
  rw [←run_add]
  exact clear a _ (by omega)

def simulation : Simulation (@CTS.next program) target.marked alarm where
  Rel := Rel
  finish := finish
  advance := advanceVisit

theorem single (p : simulation.Rel c x) (q : simulation.Rel e x) : c=e := by
  obtain ⟨s,i,t,h,rfl,u⟩ := p
  obtain ⟨r,j,v,f,rfl,z⟩ := q
  obtain ⟨rfl,rfl⟩ := unique (u.symm.trans z)
  have bound {i j : Nat} (a : Visit s i t) (b : Visit s j t) (l : i<j) : False := by
    have e := earlier s l b.1
    have v : t=stamp s i := a.2.2.resolve_right (by have := b.1;omega)
    have w := b.2.1
    omega
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact False.elim (bound h f l)
  · rfl
  exact False.elim (bound f h l)

theorem initialized (w : Word) (l : w.length≤2) :
    simulation.Rel (CTS.initial program w) (code.row w) := by
  rw [encoded]
  have e : stamp (take w) 0=0 := by
    simp [stamp,Flare.Focus.Path.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  exact ⟨take w,0,0,⟨by omega,by omega,.inl e.symm⟩,
    by rw [current,short l];rfl,rfl⟩

theorem correct (w : Word) (l : w.length≤2) :
    Halts CTS.next target.marked (CTS.initial program w) ↔ alarm.eventually (code.row w) :=
  simulation.correct (initialized w l)

end Rule30.Quick.Stop.Free.Port.Queue
