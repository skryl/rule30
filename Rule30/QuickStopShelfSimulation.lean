import Rule30.QuickStopShelfUnique

/-! One functional positive-duration simulation.
The relation continues at every command of the productive tapes.
After exhaustion the empty source idles while the oscillator runs. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open CTS (halted)
open Rotor.Front.Pair.Compass.Pulse (Word)

def Visit (s : Tape) (i t : Nat) :=
  Can s i ∧ stamp s i≤t ∧
  (t=stamp s i ∨ (¬Can s (i+1) ∧ hot s=false))

def Rel (c : CTS.Config program) (x : Row) :=
  ∃ s i t, Visit s i t ∧ c=current s i ∧ x=run (start s) t

variable {s : Tape} {i t : Nat} {c e : CTS.Config program} {x : Row}

theorem earlier (s : Tape) {i j : Nat} (h : i<j) (l : Can s j) : stamp s i<stamp s j :=
  Binary.earlier (loaded s) rfl (liveTo s l) h

private theorem ahead (s : Tape) : stamp s (stop s)<date s := by
  have a := earlyBound s (Nat.le_refl _)
  have b := bounds s
  unfold date;omega

theorem clear (h : Visit s i t) (u : Nat) (l : u<t) :
    ¬alarm.fires (run (start s) u) := by
  rw [exact]
  rintro ⟨g,rfl⟩
  have z := ahead s
  have v : t=stamp s i := h.2.2.resolve_right (fun v => Bool.false_ne_true (v.2.symm.trans g))
  have a := h.1.resolve_right (fun b => Bool.false_ne_true (b.1.symm.trans g))
  rcases Nat.lt_or_eq_of_le a with q|q
  · have p := earlier s q (.inl (Nat.le_refl _))
    omega
  rw [q] at v
  omega

theorem finish (g : Rel c x) (f : target.marked c) : alarm.eventually x := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  have n : ¬Can s (i+1) := fun r => (prior s r).2 f
  obtain ⟨l,rfl⟩ := (finalStep s h.1 n).resolve_right (fun u => silent s u.1 _ f)
  have e := ahead s
  have d : t=stamp s (stop s) := h.2.2.resolve_right (fun v => Bool.false_ne_true (v.2.symm.trans l))
  refine ⟨date s-t,?_⟩
  rw [←run_add,Nat.add_sub_of_le (by omega),exact]
  exact ⟨l,rfl⟩

theorem advanceVisit (g : Rel c x) (f : ¬target.marked c) :
    ∃ k,0<k ∧ Rel (CTS.next c) (run x k) ∧ ∀ j<k,¬alarm.fires (run x j) := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  by_cases v : Can s (i+1)
  · have b : t=stamp s i := h.2.2.resolve_right (fun e => e.1 v)
    have z := earlier s (show i<i+1 by omega) v
    have a : Visit s (i+1) (stamp s (i+1)) := ⟨v,Nat.le_refl _,.inl rfl⟩
    refine ⟨stamp s (i+1)-t,by omega,?_,?_⟩
    · rw [←run_add,Nat.add_sub_of_le (by omega)]
      exact ⟨s,i+1,_,a,(Flare.Focus.Path.successor ..).symm,rfl⟩
    intro j l
    rw [←run_add]
    exact clear a _ (by omega)
  obtain ⟨n,m⟩ := (finalStep s h.1 v).resolve_left (fun y => f (by rw [y.2];exact (boundary s).1.mpr y.1))
  have y : CTS.next (current s i)=current s i := by
    rw [CTS.next,show (current s i).tape=[] from m]
  have a : Visit s i (t+1) :=
    ⟨h.1,Nat.le_succ_of_le h.2.1,.inr ⟨v,n⟩⟩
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
    have v : t=stamp s i := a.2.2.resolve_right (fun q => q.1 (before s b.1 l))
    have w := b.2.1
    omega
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact False.elim (bound h f l)
  · rfl
  exact False.elim (bound f h l)

theorem initialized (s : Tape) :
    simulation.Rel (CTS.initial program (tape s)) (code.row (tape s)) := by
  rw [encoded,back]
  have e : stamp s 0=0 := by
    simp [stamp,Binary.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  exact ⟨s,0,0,⟨.inl (by omega),by omega,.inl e.symm⟩,rfl,rfl⟩

theorem correct (s : Tape) :
    Halts CTS.next target.marked (CTS.initial program (tape s)) ↔
      alarm.eventually (code.row (tape s)) :=
  simulation.correct (initialized s)

theorem busyCan (h : busy s=true) (i : Nat) : Can s i := by
  have y := running s h
  simp [busy] at h
  exact .inr ⟨h.1,fun j _ => y j⟩

theorem liveVisit (h : busy s=true) (i : Nat) :
    simulation.Rel (current s i) (run (start s) (stamp s i)) :=
  ⟨s,i,_,⟨busyCan h i,Nat.le_refl _,.inl rfl⟩,rfl,rfl⟩

end Rule30.Quick.Stop.Free.Port.Shelf
