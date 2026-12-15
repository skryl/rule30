import Rule30.ForwardLoomHistoryRun

/-! Positive-duration simulation on the displayed family, with
all launches before a mark related at actual raw Queue times. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open ForwardLoom.Duel (Layout)
open Focus.Path (state)
open Duel (raw)
open Sync (stamp)

variable {m n : Nat} {b : Bool} {i : Nat}

def reached (m n : Nat) (b : Bool) (i : Nat) :=
  run (start m n b) (stamp m n b i)

inductive Rel : State → Row → Prop where
  | launch (m n : Nat) (b : Bool) (i : Nat) (h : Couple.Path target (raw m n b) i) :
      Rel (state program (raw m n b) i) (reached m n b i)

theorem before (h : Couple.Path target (raw m n b) i)
    (a : Reaches (CTS.initial program (raw m n b))) :
    stamp m n b i<signal m n := by
  obtain ⟨j,l,e⟩ := (due _).mp a
  have u : i≤j := Nat.le_of_not_lt (fun r => (h j r).2 e)
  rw [Duel.length] at l
  have v := early m n b (by omega : i≤deadline (Duel.size m n))
  omega

theorem clear (h : Couple.Path target (raw m n b) i) :
    ∀ t<stamp m n b i,¬Prefix.alarm.fires (run (start m n b) t) := by
  intro t g a
  have e := (exact m n b).mp ⟨_,a⟩
  exact ((report m n b).1 e).2 t (Nat.lt_trans g (before h e)) ((Prefix.fires _).mp a)

variable {c : State} {x : Row}

theorem marked (h : Rel c x) (e : Mark c) : Prefix.alarm.eventually x := by
  cases h with
  | launch m n b i h =>
    have z : Reaches (CTS.initial program (raw m n b)) := ⟨i,e⟩
    refine ⟨signal m n-stamp m n b i,?_⟩
    rw [reached,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (before h z)),Prefix.fires]
    exact ((report m n b).1 z).1

theorem advance (h : Rel c x) (e : ¬Mark c) :
    ∃ t,0<t ∧ Rel (CTS.next c) (run x t) ∧ ∀ j<t,¬Prefix.alarm.fires (run x j) := by
  cases h with
  | launch m n b i h =>
    have z := live h
    have a : Couple.Path target (raw m n b) (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
      · exact h j d
      exact ⟨z,e⟩
    have u : stamp m n b i<stamp m n b (i+1) :=
      Nat.mul_lt_mul_of_pos_left
        (Focus.Path.earlier (Sync.loaded m n b) rfl a.live (by omega : i<i+1))
        (Sync.clock m n b).positive
    refine ⟨stamp m n b (i+1)-stamp m n b i,
      by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.launch m n b (i+1) a
    intro j l
    rw [reached,←run_add]
    exact clear a _ (by omega)

def simulation : Simulation (@CTS.next program) target.marked Prefix.alarm where
  Rel := Rel
  finish := marked
  advance := advance

private theorem zero (x : Row) (p : Nat) (w : Bits) :
    run x (p*Focus.Path.elapsed program w 0)=x := by
  simp [Focus.Path.elapsed,state,iterateSource,CTS.initial,run]

theorem initialized (m n : Nat) (b : Bool) :
    simulation.Rel (CTS.initial program (raw m n b)) (code.row (raw m n b)) := by
  have a : reached m n b 0=code.row (raw m n b) :=
    zero (start m n b) (Sync.clock m n b).P (raw m n b)
  rw [←a]
  exact Rel.launch m n b 0 (by intro _ l;omega)

theorem clockTime (m n : Nat) (b : Bool) (i : Nat) :
    stamp m n b i=(clock m n b).P*Focus.Path.elapsed program (raw m n b) i := by
  have r : (clock m n b).P=(Sync.clock m n b).P := by
    change (Focus.Path.seed program).P*Sync.factor m n b=
      (Focus.Path.seed program).P*Sync.factor m n b
    rfl
  rw [r];rfl

private theorem invert {s : State} {y : Row} (h : simulation.Rel s y) :
    ∃ m n b i, Couple.Path target (raw m n b) i ∧ s=state program (raw m n b) i ∧
      y=snapshot m n b (stamp m n b i) := by
  cases h with
  | launch m n b i a => exact ⟨m,n,b,i,a,rfl,rfl⟩

theorem single {s d : State} (f : simulation.Rel s x) (g : simulation.Rel d x) : s=d := by
  obtain ⟨m,n,b,i,u,rfl,h⟩ := invert f
  obtain ⟨j,k,a,z,v,rfl,l⟩ := invert g
  obtain ⟨rfl,rfl,rfl,e⟩ := unique (h.symm.trans l)
  have strict {i z : Nat} (h : Couple.Path target (raw m n b) z) (a : i<z) :
      stamp m n b i<stamp m n b z :=
    Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (Sync.loaded m n b) rfl h.live a)
      (Sync.clock m n b).positive
  rcases Nat.lt_trichotomy i z with p|p|p
  · exact False.elim ((Nat.ne_of_lt (strict v p)) e)
  · rw [p]
  exact False.elim ((Nat.ne_of_lt (strict u p)) e.symm)

end Rule30.SparseTag.History
