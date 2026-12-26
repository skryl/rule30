import Rule30.SuccinctBalanceDoubleSeed
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadReceivers

/-! One ordinary finite seed for each pair of compact tables, binary
address and enable. The first stationary pulse starts a sequence of
comparisons. A positive comparison yields a fresh pulse at its own
receiver. A negative comparison leaves later ticks unconstrained. -/
namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
attribute [local irreducible] Rule30.run

def encode (v u : Word) (a : List Bool) (b : Bool) := b :: (v.code++(u.code++a))

def machine : Loader where
  left := westSide
  right := eastSide
  compile
    | [] => ⟨0,.lit []⟩
    | b::z =>
      match Word.parse z.length z with
      | none => ⟨0,.lit []⟩
      | some (v,r) =>
        match Word.parse r.length r with
        | none => ⟨0,.lit []⟩
        | some (u,a) => seed (pad v (address a)) (pad u (address a)) (address a) b

theorem cost (v u : Word) (a : List Bool) (b : Bool) :
    (encode v u a b).length=v.code.length+u.code.length+a.length+1 := by
  simp [encode,Nat.add_assoc]

theorem installed (v u : Word) (a : List Bool) (b : Bool) :
    machine.explicit.row (encode v u a b)=board v u a b := by
  rw [←Loader.equal,Loader.install]
  simp only [machine,encode,Word.parse_ok v (u.code++a) (v.code++(u.code++a)).length (by simp),
    Word.parse_ok u a (u.code++a).length (by simp)]
  exact same _ _ _ _

theorem enabled (v u : Word) (a : List Bool) (b : Bool) :
    detector.eventually (machine.explicit.row (encode v u a b)) ↔ b=true := by
  rw [installed]
  constructor
  · rintro ⟨t,h⟩
    cases b
    · exact False.elim (silent _ _ _ _ h)
    rfl
  intro e
  have f := (firstAt v u a b _).mpr ⟨e,rfl⟩
  exact ⟨_,(detects _).mpr f.1⟩

theorem receivers (v u : Word) (a : List Bool) (b : Bool) (t j : Nat) :
    let x := machine.explicit.row (encode v u a b)
    Tile.first x t →
      (Quad.first x j (t+21618*j+10780) ↔
        v.bit (value a+j)=false ∧ u.bit (value a+j)=false) ∧
      run x (t+21618*j+14090) (-5442-7714*↑j)=
        (!(v.bit (value a+j) || u.bit (value a+j))) := by
  rw [installed]
  intro x h
  refine ⟨?_,(stream h j).2.2⟩
  unfold x board at h ⊢
  rw [exactRow] at h ⊢
  simpa only [pair,addressAt] using Quad.fresh h j

end Rule30.Succinct.Charge.Double
