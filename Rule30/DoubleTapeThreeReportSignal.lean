import Rule30.DoubleTapeThreeReport

/-!
Exact stationary reporting over any schedule. Flags on the initial
tape identify only which boundaries may report. Their live trits
still determine the result, and all three trits remain usable at
every other boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false

variable {p : Cycle.Stream} {r : Flags} {m n i t : Nat} {x y : Row} {q : State}

theorem start (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) :
    Site m p r 0 (input m p r q) q := Cycle.start _ _

def done (r : Flags) (s : Safe.Source) := r s.1=true ∧ s.2=0

def simulation (h : fits m p) (r : Flags) :
    Simulation (Safe.step p) (done r) (Safe.alarm (3*m+1)) where
  Rel s x := Site m p r s.1 x s.2
  finish := by
    intro s x a b
    exact ⟨0,a.mark.mpr b⟩
  advance := by
    intro s x a b
    exact ⟨period m p s.1,by unfold period wait;omega,a.step.2,
      fun _ lt z => b ((a.exact h lt).mp z).2⟩

theorem correct (h : fits m p) (r : Flags) (q : State) :
    Halts (Safe.step p) (done r) (0,q) ↔
      (Safe.alarm (3*m+1)).eventually (input m p r q) :=
  (simulation h r).correct (start m p r q)

theorem Site.execute (h : Site m p r 0 x q) (i : Nat) :
    Site m p r i (run x (clock m p i)) (Cycle.state p q i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [clock,run_add,Cycle.state];exact ih.step.2

theorem later (m : Nat) (p : Cycle.Stream) (n : Nat) : n≤clock m p n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [clock,period,wait];omega

theorem Site.exact_time (h : Site m p r 0 x q) (b : fits m p) (t : Nat) :
    (Safe.alarm (3*m+1)).fires (run x t) ↔
      ∃ i, t=clock m p i ∧ r i=true ∧ Cycle.state p q i=0 := by
  constructor
  · intro a
    have interval (n : Nat) (le : t<clock m p n) :
        ∃ i, t=clock m p i ∧ r i=true ∧ Cycle.state p q i=0 := by
      induction n with
      | zero => rw [clock] at le;omega
      | succ n ih =>
        by_cases early : t<clock m p n
        · exact ih early
        rw [clock] at le
        have v := (h.execute n).exact b (t:=t-clock m p n) (by omega)
        rw [←run_add,show clock m p n+(t-clock m p n)=t by omega] at v
        obtain ⟨e,f⟩ := v.mp a
        exact ⟨n,by omega,f⟩
    exact interval (t+1) (later _ _ _)
  rintro ⟨i,rfl,e⟩
  exact (h.execute i).mark.mpr e

theorem exact_time (b : fits m p) (r : Flags) (q : State) (t : Nat) :
    (Safe.alarm (3*m+1)).fires (run (input m p r q) t) ↔
      ∃ i, t=clock m p i ∧ r i=true ∧ Cycle.state p q i=0 :=
  (start m p r q).exact_time b t

theorem periodic (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State)
    (a d : Nat) (pos : 0<d) (e : ∀ i, a≤i → p (i+d)=p i)
    (f : ∀ i, a≤i → r (i+d)=r i) : eventuallyRepeats (input m p r q) := by
  apply Cycle.periodic (wrap m p r) q (slots m*a) (slots m*d)
    (Nat.mul_pos (by unfold slots;omega) pos)
  intro i hi
  have k : 0<slots m := by unfold slots;omega
  have le : a≤i/slots m := (Nat.le_div_iff_mul_le k).mpr (by rwa [Nat.mul_comm])
  simp only [wrap,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ k,e _ le,f _ le]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report
