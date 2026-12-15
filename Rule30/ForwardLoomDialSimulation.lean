import Rule30.ForwardLoomDialTiming

/-! All comparison inputs use the same positive-duration
simulation. The separate digit perturbations are diagnostics. -/
namespace Rule30.SparseTag.Ratio.Dial
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open ForwardLoom.Scale (detector)
open Focus.Path (elapsed state)

def stamp (n : Nat) (w : Bits) (i : Nat) := (clock n (launch 0 w)).P*elapsed program w i

variable {n i j : Nat} {w : Bits}

theorem increasing (n : Nat) (h : Focus.Path.live program w j) (l : i<j) :
    stamp n w i<stamp n w j :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded n (launch 0 w)) rfl h l)
    (clock n _).positive

theorem clear (h : Word n w) (a : Couple.Path target w i)
    {t : Nat} (b : t<stamp n w i) : ¬detector.fires (run (code.row w) t) := by
  intro f
  rcases h with rfl|⟨m,l,rfl⟩
  · have k : i≤index n := Nat.le_of_not_lt fun g => (a _ g).2 (marked n)
    have r : stamp n (raw n true) i≤stamp n (raw n true) (index n) := by
      rcases Nat.lt_or_eq_of_le k with l|l
      · exact Nat.le_of_lt (increasing n (path n).live l)
      rw [l];omega
    have u : stamp n (raw n true) (index n)=(station n).ticks := by
      rw [stamp,←ageEq,period,duration]
    rw [u] at r
    rw [encoded n _ (Ratio.length n true)] at f
    exact (station n).before ((station n).source (rate n*entry n)) (by omega) f
  exact no n m ((correct n (.inr ⟨m,l,rfl⟩)).mp ⟨_,f⟩)

inductive Rel : State → Row → Prop where
  | launch (n : Nat) (w : Bits) (i : Nat) (h : Word n w) (a : Couple.Path target w i) :
    Rel (state program w i) (run (code.row w) (stamp n w i))

def simulation : Simulation (@CTS.next program) target.marked detector where
  Rel := Rel
  finish := by
    intro s x h z
    cases h with
    | launch n w i f a =>
      obtain ⟨t,g⟩ := (correct n f).mpr ⟨i,z⟩
      have b : stamp n w i≤t := Nat.le_of_not_lt fun r => clear f a r g
      refine ⟨t-stamp n w i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le b]
  advance := by
    intro s x h z
    cases h with
    | launch n w i f a =>
      have d : Couple.Path target w (i+1) := by
        intro j l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|r
        · exact a j r
        subst j
        refine ⟨?_,z⟩
        rcases f with rfl|⟨m,_,rfl⟩
        · have u : i≤index n := Nat.le_of_not_lt fun e => (a _ e).2 (marked n)
          obtain ⟨_,_,_,g⟩ := Lens.existsAt n true u
          exact fun v => List.cons_ne_nil _ _ (g.symm.trans v)
        exact forever n m i
      have g := increasing n d.live (by omega : i<i+1)
      refine ⟨stamp n w (i+1)-stamp n w i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt g),←Focus.Path.successor]
        exact Rel.launch n w (i+1) f d
      intro j l
      rw [←run_add]
      exact clear f d (by omega)

theorem initialized (h : Word n w) :
    simulation.Rel (CTS.initial program w) (code.row w) := by
  have a : stamp n w 0=0 := by
    simp [stamp,elapsed,state,iterateSource,CTS.initial]
  have u := Rel.launch n w 0 h (by intro _ l;omega)
  rw [a,run] at u
  exact u

end Rule30.SparseTag.Ratio.Dial
