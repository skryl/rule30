import Rule30.CompassBellCrestGridUniform

/-!
A single-valued simulation relation on the indicated source
language. It advances through every binary command and preserves
the phase-15 head and detector values at the sampled rows.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
open Watched (alarm)

variable {a : Input} {j : Nat} {s r : CTS.Config target.prog} {x : Row}

theorem Input.Ready.next (h : a.Ready j) (m : ¬target.marked (a.atStep j)) :
    a.Ready (j+1) := by
  intro i l
  by_cases b : i=j
  · rw [b];exact m
  exact h _ (by omega)

def sim : Simulation (@CTS.next target.prog) target.marked alarm where
  Rel s x := ∃ (a : Input) (j : Nat),a.Ready j ∧ s=a.atStep j ∧ x=a.scene j
  finish := by
    rintro _ _ ⟨a,j,h,rfl,rfl⟩ m
    exact ⟨0,(Input.immediate h).mpr m⟩
  advance := by
    rintro _ _ ⟨a,j,h,rfl,rfl⟩ m
    have d : a.time j<a.time (j+1) := a.strict (Nat.lt_succ_self j)
    refine ⟨a.time (j+1)-a.time j,by omega,⟨a,j+1,h.next m,?_,?_⟩,?_⟩
    · exact (advance _ _).symm
    · rw [Input.scene,Input.scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [Input.scene,←run_add]
    exact Input.prior (h.next m) (by omega)

theorem init (a : Input) : sim.Rel (initial a.seed) a.row :=
  ⟨a,0,fun _ l => by omega,rfl,rfl⟩

theorem functional (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rcases g with ⟨b,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := Input.identified p q e
  rfl

theorem reads (h : sim.Rel s x) (q : s.phase=target.mark) : s.tape.head?=some (x (-1)) := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rw [Input.head p q]
  have z := a.active p
  cases k : (a.atStep i).tape with
  | nil => contradiction
  | cons => rfl

theorem instant (h : sim.Rel s x) : alarm.fires x ↔ target.marked s := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  exact Input.immediate p

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
