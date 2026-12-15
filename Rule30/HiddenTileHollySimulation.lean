import Rule30.HiddenTileHollyDetector

/-! Use the project's simulation relation on the proved domain.
There is no initialization proof here for arbitrary cyclic tag tapes. -/
namespace Rule30.HiddenTile.Holly.Home.Queue
open CTS (Program Config)
open Ivy.Fifo (config line)

def Related (p : Program) (c : Config p) (x : Row) :=
  ∃w z k,Fits p w ∧ Loaded z p w ∧ c=config p w k ∧ x=orbit z k

variable {p : Program} {w : List Bool} {x : Row}

theorem Loaded.init (g : Loaded x p w) (a : Fits p w) : Related p (CTS.initial p w) x :=
  ⟨w,x,0,a,g,rfl,rfl⟩

def simulation (p : Program) : Simulation (@CTS.next p) (@CTS.halted p) detector where
  Rel := Related p
  finish := by
    rintro _ _ ⟨w,z,k,a,g,rfl,rfl⟩ h
    refine ⟨965,?_⟩
    rw [orbit,←run_add]
    exact (g.spatial a _).mpr ⟨k,rfl,h⟩
  advance := by
    rintro _ _ ⟨w,z,k,a,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨w,z,k+1,a,g,(Ivy.Fifo.config.succ p w k).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l b
    rw [orbit,←run_add,g.spatial a] at b
    obtain ⟨u,e,q⟩ := b
    have r : k=u := by unfold anchor period at *;omega
    exact h (r.symm ▸ q : line p w k=[])

theorem simulationDomain (p : Program) :
    ∃e : Encoding,∀w,Fits p w → (simulation p).Rel (CTS.initial p w) (e.row w) := by
  obtain ⟨e,h⟩ := installation p
  exact ⟨e,fun w a => (h w).init a⟩

end Rule30.HiddenTile.Holly.Home.Queue
