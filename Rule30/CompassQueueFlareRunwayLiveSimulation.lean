import Rule30.CompassQueueFlareRunwayLiveSource
import Rule30.CompassQueueFlareRunwayLiveUnique

/-! Positive-duration simulation on every short tape. The live
branch runs forever at command dates. Only exhausted tapes idle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open CTS (next halted)
open Pulse (Word)

def Visit (s : Tape) (i t : Nat) :=
  Can s i ∧ stamp s i≤t ∧
  (t=stamp s i ∨ (¬Can s (i+1) ∧ date s=28644))

def Rel (c : CTS.Config program) (x : Row) :=
  ∃ s i t, Visit s i t ∧ c=current s i ∧ x=run (start s) t

variable {s : Tape} {i t : Nat} {c e : CTS.Config program} {x : Row}

theorem last (u : Can s i) (v : ¬Can s (i+1)) : i=stop s ∧ s≠branch := by
  unfold Can at u v
  have n : s≠branch := fun h => v (.inl h)
  have a := u.resolve_left n
  have b : ¬i+1≤stop s := fun h => v (.inr h)
  exact ⟨by omega,n⟩

theorem clear (h : Visit s i t) (u : Nat) (l : u<t) :
    ¬alarm.fires (run (start s) u) := by
  rw [exact]
  rintro ⟨g,rfl⟩
  have z := (boundary s).2.2.1 g
  have v : t=stamp s i := h.2.2.resolve_right (by omega)
  have b : s≠branch := by
    rintro rfl
    exact (Nat.lt_irrefl 28644) g
  rcases Nat.lt_or_eq_of_le (h.1.resolve_left b) with q|q
  · have p := earlier s q (.inr (Nat.le_refl _))
    omega
  rw [q] at v
  omega

theorem finish (g : Rel c x) (f : target.marked c) : alarm.eventually x := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  have n : ¬Can s (i+1) := fun r => (prior s r).2 f
  have u := (last h.1 n).1
  subst i
  have l := (boundary s).1.mp f
  have e := (boundary s).2.2.1 l
  have d : t=stamp s (stop s) := h.2.2.resolve_right (by omega)
  refine ⟨date s-t,?_⟩
  rw [←run_add,Nat.add_sub_of_le (by omega),exact]
  exact ⟨l,rfl⟩

theorem advanceVisit (g : Rel c x) (f : ¬target.marked c) :
    ∃ k,0<k ∧ Rel (next c) (run x k) ∧ ∀ j<k,¬alarm.fires (run x j) := by
  obtain ⟨s,i,t,h,rfl,rfl⟩ := g
  by_cases v : Can s (i+1)
  · have b : t=stamp s i := h.2.2.resolve_right (fun e => e.1 v)
    have z := earlier s (show i<i+1 by omega) v
    have a : Visit s (i+1) (stamp s (i+1)) := ⟨v,Nat.le_refl _,.inl rfl⟩
    refine ⟨stamp s (i+1)-t,by omega,?_,?_⟩
    · rw [←run_add,Nat.add_sub_of_le (by omega)]
      exact ⟨s,i+1,_,a,(Focus.Path.successor ..).symm,rfl⟩
    intro j l
    rw [←run_add]
    exact clear a _ (by omega)
  obtain ⟨rfl,b⟩ := last h.1 v
  have m := boundary s
  have n : date s=28644 := by have l := m.2.2.2;have := mt m.1.mpr f;omega
  have y : next (current s (stop s))=current s (stop s) := by
    rw [next,show (current s (stop s)).tape=[] from m.2.1.mpr ⟨n,b⟩]
  have a : Visit s (stop s) (t+1) :=
    ⟨h.1,Nat.le_succ_of_le h.2.1,.inr ⟨v,n⟩⟩
  refine ⟨1,by decide,?_,?_⟩
  · rw [←run_add]
    exact ⟨s,_,_,a,y,rfl⟩
  intro j l
  rw [←run_add]
  exact clear a _ (by omega)

def simulation : Simulation (@next program) target.marked alarm where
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

theorem initialized (w : Word) (l : w.length≤2) :
    simulation.Rel (CTS.initial program w) (code.row w) := by
  rw [encoded]
  have e : stamp (take w) 0=0 := by
    simp [stamp,Focus.Path.elapsed,Focus.Path.state,iterateSource,CTS.initial]
  exact ⟨take w,0,0,⟨.inr (by omega),by omega,.inl e.symm⟩,
    by rw [current,short l];rfl,rfl⟩

theorem correct (w : Word) (l : w.length≤2) :
    Halts next target.marked (CTS.initial program w) ↔ alarm.eventually (code.row w) :=
  simulation.correct (initialized w l)

theorem liveVisit (i : Nat) :
    simulation.Rel (current branch i) (run (start branch) (stamp branch i)) :=
  ⟨branch,i,_,⟨.inl rfl,Nat.le_refl _,.inl rfl⟩,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
