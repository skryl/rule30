import Rule30.HiddenTileHollyBridgeLoop

/-! A positive-duration simulation on a family of unbounded
initial cyclic tag tapes. The writable payload is two decisions.
The arbitrary older blocks are encoded as a stream of commands. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (Word config)

def Related (c : CTS.Config program) (x : Row) :=
  ∃z a b ds k,Loaded z a b ds ∧ c=config program (seed a b ds) k ∧ x=orbit (run z 156) k

def simulation : Simulation (@CTS.next program) (@CTS.halted program) detector where
  Rel := Related
  finish := by
    rintro _ _ ⟨z,a,b,ds,k,g,rfl,rfl⟩ h
    refine ⟨965,?_⟩
    rw [orbit,←run_add,←run_add]
    exact (g.spatial _).mpr ⟨k,rfl,h⟩
  advance := by
    rintro _ _ ⟨z,a,b,ds,k,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨z,a,b,ds,k+1,g,(Ivy.Fifo.config.succ program _ k).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l v
    rw [orbit,←run_add,←run_add,g.spatial] at v
    obtain ⟨u,e,q⟩ := v
    have r : k=u := by unfold Direct.date anchor period at *;omega
    exact h (r.symm ▸ q : source a b ds k=[])

variable {x : Row} {a b : Bool} {ds : Word}

theorem Loaded.init (g : Loaded x a b ds) :
    simulation.Rel (CTS.initial program (seed a b ds)) (run x 156) :=
  ⟨x,a,b,ds,0,g,rfl,by rw [orbit,Nat.mul_zero,run]⟩

theorem Loaded.halts (g : Loaded x a b ds) :
    Halts CTS.next CTS.halted (CTS.initial program (seed a b ds)) ↔ detector.eventually x := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,(g.spatial _).mpr ⟨k,rfl,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨k,_,q⟩ := (g.spatial t).mp h
  exact ⟨k,q⟩

theorem experiment (ds : Word) :
    ∃e : Encoding,Direct.Pins e ∧ ∀a b,
      let z := e.row (pins a b)
      Loaded z a b ds ∧ simulation.Rel (CTS.initial program (seed a b ds)) (run z 156) ∧
      (Halts CTS.next CTS.halted (CTS.initial program (seed a b ds)) ↔ detector.eventually z) ∧
      (detector.eventually z ↔ ¬(a=true ∧ b=true)) ∧
      (∀k,read (run z 156) ds k=(source a b ds k).head?.getD false) ∧
      ∀j,j<ds.length →
        let t := 156+(period*date j+64389)
        run z t 2380=digit ds j ∧ run z t 2382=b ∧ run z t 2383=a := by
  obtain ⟨e,q,g⟩ := installation ds
  refine ⟨e,q,fun a b => ⟨g a b,(g a b).init,(g a b).halts,(g a b).result,
    fun k => ((g a b).turn k).head,fun j h => ?_⟩⟩
  dsimp only
  rw [run_add]
  exact ((g a b).turn _).window h

end Rule30.HiddenTile.Holly.Home.Bridge
