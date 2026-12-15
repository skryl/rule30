import Rule30.CompassQueueFlareGrowthClock

/-! A source-step simulation with unboundedly many full generations
on the positive inputs and unbounded tape length on negatives. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open CTS (Config next)
open Prefix (alarm)

def reached (d : Nat) (b : Bool) (i : Nat) :=
  run (code.row (input d b)) (stamp d b i)

inductive Rel : Config program → Row → Prop where
  | atLaunch (d : Nat) (b : Bool) (i : Nat) (h : b=true → i≤steps d) :
      Rel (atStep (input d b) i) (reached d b i)

theorem finish {s : Config program} {x : Row} (g : Rel s x)
    (e : target.marked s) : alarm.eventually x := by
  rw [Prefix.hears]
  cases g with
  | atLaunch d b i h =>
    cases b
    · exact False.elim ((endless d i).2 e)
    have z : i=steps d := (Nat.lt_or_eq_of_le (h rfl)).resolve_left
      (fun l => ((firstMark d).1 i l).2 e)
    rw [reached,z,timing]
    have a := earliest d
    exact ⟨315+208*time d true,by rw [←run_add,
      show time d true+(315+208*time d true)=315+209*time d true by omega];exact a.1⟩

theorem advance {s : Config program} {x : Row} (g : Rel s x)
    (e : ¬target.marked s) :
    ∃ t,0<t ∧ Rel (next s) (run x t) ∧ ∀ j<t,¬alarm.fires (run x j) := by
  cases g with
  | atLaunch d b i h =>
    have a : b=true → i+1≤steps d := by
      intro p
      have v := h p
      have u : i≠steps d := by
        intro z;rw [z] at e;exact e ((promoted d b).mpr p)
      omega
    have l := strict d b i (i+1) a (by omega)
    refine ⟨stamp d b (i+1)-stamp d b i,by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (Nat.le_of_lt l),
        atStep,←Focus.Path.successor]
      exact .atLaunch d b (i+1) a
    intro j hj
    rw [reached,←run_add]
    cases b
    · rw [Prefix.fires]
      exact fun z => quiet d ⟨_,z⟩
    apply (guard d true _ _).1
    rcases Nat.lt_or_eq_of_le (a rfl) with v|v
    · have z := strict d true (i+1) (steps d) (by simp) v
      rw [timing] at z
      omega
    rw [v,timing] at hj
    omega

def simulation : Simulation (@next program) target.marked alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem correct (d : Nat) (b : Bool) :
    Halts next target.marked (begin (input d b)) ↔ alarm.eventually (code.row (input d b)) := by
  have g : reached d b 0=code.row (input d b) := by
    simp [reached,stamp,age,Focus.Path.elapsed,Focus.Path.state,iterateSource,CTS.initial,run]
  have a := Rel.atLaunch d b 0 (by omega)
  rw [g] at a
  exact simulation.correct a

theorem grows (limit : Nat) (d : Nat) :
    let c := clock d false
    ∃ r i,limit<i ∧
      let s := atStep (input d false) i
      let n := age d false i
      limit<s.tape.length ∧ Writes s ∧ c.State s n ∧
      c.parse (c.row n) (3*i) s.tape=true ∧
      ¬alarm.eventually (reached d false i) ∧ i=writeAt d r := by
  obtain ⟨a,b,c,e,_,_⟩ := writing d (limit+1)
  refine ⟨limit+1,writeAt d (limit+1),by unfold writeAt;omega,?_,b,c,e,?_,rfl⟩
  · dsimp only
    rw [a]
    omega
  rw [Prefix.hears]
  rintro ⟨u,g⟩
  rw [reached,←run_add] at g
  exact quiet d ⟨_,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
