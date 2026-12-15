import Rule30.WatchHeadCanalDualReport

/-! A single simulation relation for both positive dates and all
lengths. Its transitions have exactly the raw Queue durations,
including arbitrarily many returns on the unmarked input. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed successor)
open Column.Heartbeat (lost pulse)
set_option maxRecDepth 4500

def stamp (n : Nat) (a b : Bool) (i : Nat) := 2*elapsed program (raw n a b) i
def physical (n : Nat) (a b : Bool) (i : Nat) := run (start n a b) (stamp n a b i)

inductive Rel : Config → Row → Prop where
  | launch (n : Nat) (a b : Bool) (i : Nat) (v : Valid n a b) (l : b=true → i≤index n) :
      Rel (state program (raw n a b) i) (physical n a b i)

variable (n : Nat) (a b : Bool)

theorem arriving : stamp n a true (index n)=date n a := by rw [date,trueAge];rfl

theorem before (i : Nat) (e : i≤index n) : stamp n a true i≤date n a := by
  rcases Nat.lt_or_eq_of_le e with h|rfl
  · have z := Focus.Path.earlier (rawClock n a true) (entrance n a true)
      (path n a true).live h
    rw [←arriving,stamp,stamp];omega
  exact Nat.le_of_eq (arriving n a)

theorem forward (i : Nat) (l : b=true → i≤index n) :
    stamp n a b i<stamp n a b (i+1) := by
  obtain ⟨_,_,_,g,_,e,_⟩ := advancing n a b i l
  rw [stamp,stamp];omega

variable {s : Config} {x : Row}

theorem finish (h : Rel s x) (k : target.marked s) : Prefix.alarm.eventually x := by
  cases h with
  | launch n a b i v l =>
    obtain ⟨t,e⟩ := (result n a b v).mpr ((source n a b).mp ⟨i,k⟩)
    have m : stamp n a b i≤t := by
      apply Nat.le_of_not_gt
      intro u
      apply quiet n a b v t _ e
      intro c
      subst b
      have r := before n a i (l rfl)
      have d := timely n a
      unfold deadline;omega
    refine ⟨t-stamp n a b i,?_⟩
    rwa [physical,←run_add,Nat.add_sub_of_le m]

theorem advance (h : Rel s x) (k : ¬target.marked s) :
    ∃ t,0<t ∧ Rel (CTS.next s) (run x t) ∧ ∀ j<t,¬Prefix.alarm.fires (run x j) := by
  cases h with
  | launch n a b i v l =>
    have e : b=true → i+1≤index n := by
      intro c
      subst b
      rcases Nat.lt_or_eq_of_le (l rfl) with f|rfl
      · omega
      exact False.elim (k (marked n a))
    have u := forward n a b i l
    refine ⟨stamp n a b (i+1)-stamp n a b i,by omega,?_,?_⟩
    · rw [physical,←run_add,Nat.add_sub_of_le (by omega),←successor]
      exact Rel.launch n a b (i+1) v e
    intro j r
    rw [physical,←run_add]
    apply quiet n a b v
    intro c
    subst b
    have f := before n a (i+1) (e rfl)
    have d := timely n a
    unfold deadline;omega

def simulation : Simulation (@CTS.next program) target.marked Prefix.alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem initial (h : Valid n a b) :
    simulation.Rel (CTS.initial program (raw n a b)) (code.row (raw n a b)) := by
  rw [encoded]
  have z : physical n a b 0=start n a b := by
    simp [physical,stamp,elapsed,state,iterateSource,CTS.initial,run]
  rw [←z]
  exact Rel.launch n a b 0 h (by omega)

theorem equivalence (h : Valid n a b) :
    Halts CTS.next target.marked (CTS.initial program (raw n a b)) ↔
      ∃t,lost (code.row (raw n a b)) t := by
  rw [encoded,source,loss n a b h]

theorem diagnostic :
    let q := clock n a true
    let t := date n a
    let i := q.tap (address n+1)+↑t
    let y := changed n a
    run q.x t i=true ∧ y t i=false ∧
    (∀j,y t j≠run q.x t j ↔ j=i) ∧
    (∀u,y u 2=pulse u) ∧ (∀u,¬Prefix.alarm.fires (y u)) := by
  dsimp only
  rw [location]
  have e : changed n a (date n a)=interrupt n a := after n a 0
  rw [e]
  refine ⟨launched n a,?_,single n a,restored n a,vetoed n a⟩
  exact Bool.eq_false_iff.mpr (fun r => (single n a _).mpr rfl (r.trans (launched n a).symm))

end Rule30.Cable.Dual
