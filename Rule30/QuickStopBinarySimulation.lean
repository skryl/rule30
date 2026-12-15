import Rule30.QuickStopBinarySource

/-! One functional positive-duration simulation.
The relation continues at every command of the productive tape.
After exhaustion the empty source idles while the oscillator runs. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open CTS (halted)
open Rotor.Front.Pair.Compass.Pulse (Word)

def Visit (s : Tape) (i t : Nat) :=
  Can s i ∧ stamp s i≤t ∧
  (t=stamp s i ∨ (¬Can s (i+1) ∧ hot s=false))

def Rel (c : CTS.Config program) (x : Row) :=
  ∃ s i t, Visit s i t ∧ c=current s i ∧ x=run (start s) t

variable {s : Tape} {i t : Nat} {c e : CTS.Config program} {x : Row}

theorem finalStep (u : Can s i) (v : ¬Can s (i+1)) : i=stop s ∧ busy s≠true := by
  unfold Can at u v
  have n : busy s≠true := fun h => v (.inl h)
  have a := u.resolve_left n
  have b : ¬i+1≤stop s := fun h => v (.inr h)
  exact ⟨by omega,n⟩

theorem clear (h : Visit s i t) (u : Nat) (l : u<t) :
    ¬alarm.fires (run (start s) u) := by
  rw [exact]
  rintro ⟨g,rfl⟩
  have z := (boundary s).2.2 g
  unfold date at l
  have v : t=stamp s i := h.2.2.resolve_right (fun v => Bool.false_ne_true (v.2.symm.trans g))
  have b : busy s≠true := by
    intro u
    exact (alive s u (stop s)).2 ((boundary s).1.mpr g)
  rcases Nat.lt_or_eq_of_le (h.1.resolve_left b) with q|q
  · have p := earlier s q (.inr (Nat.le_refl _))
    omega
  rw [q] at v
  omega

theorem finish (g : Rel c x) (f : target.marked c) : alarm.eventually x := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  have n : ¬Can s (i+1) := fun r => (prior s r).2 f
  have u := (finalStep h.1 n).1
  subst i
  have l := (boundary s).1.mp f
  have e : stamp s (stop s)<date s := by
    have v := (boundary s).2.2 l
    unfold date;omega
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
  obtain ⟨rfl,b⟩ := finalStep h.1 v
  have m := boundary s
  have n : hot s=false := Bool.eq_false_iff.mpr (mt m.1.mpr f)
  have y : CTS.next (current s (stop s))=current s (stop s) := by
    rw [CTS.next,show (current s (stop s)).tape=[] from m.2.1.mpr ⟨n,b⟩]
  have a : Visit s (stop s) (t+1) :=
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
  exact ⟨s,0,0,⟨.inr (by omega),by omega,.inl e.symm⟩,rfl,rfl⟩

theorem correct (s : Tape) :
    Halts CTS.next target.marked (CTS.initial program (tape s)) ↔
      alarm.eventually (code.row (tape s)) :=
  simulation.correct (initialized s)

theorem liveVisit (h : busy s=true) (i : Nat) :
    simulation.Rel (current s i) (run (start s) (stamp s i)) :=
  ⟨s,i,_,⟨.inl h,Nat.le_refl _,.inl rfl⟩,rfl,rfl⟩

end Rule30.Quick.Stop.Free.Port.Pairs
