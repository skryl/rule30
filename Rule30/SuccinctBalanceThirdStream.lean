import Rule30.SuccinctBalanceThirdSeed

/-! Full additions at fixed locations and times from three independently
encoded words. The stream extends beyond the finite data. Every later
triple of input bits is specified in advance. -/
namespace Rule30.Succinct.Charge.Trio
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 3700
attribute [local irreducible] Rule30.run

def encode (v u w : Word) (b : Bool) := b :: (v.code++(u.code++w.code))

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
        | some (u,t) =>
          match Word.parse t.length t with
          | none => ⟨0,.lit []⟩
          | some (w,_) => seed v u w b

theorem cost (v u w : Word) (b : Bool) :
    (encode v u w b).length=v.code.length+u.code.length+w.code.length+1 := by
  simp [encode,Nat.add_assoc]

theorem installed (v u w : Word) (b : Bool) :
    machine.explicit.row (encode v u w b)=Triple.row (triple v u w) b := by
  have e : Word.parse w.code.length w.code=some (w,[]) := by
    simpa using Word.parse_ok w [] w.code.length (Nat.le_refl _)
  rw [←Loader.equal,Loader.install]
  simp only [machine,encode,Word.parse_ok v (u.code++w.code)
    (v.code++(u.code++w.code)).length (by simp),
    Word.parse_ok u w.code (u.code++w.code).length (by simp),e]
  exact (same _ _ _ _).trans (exactRow _ _ _ _)

theorem enabled (v u w : Word) (b : Bool) :
    detector.eventually (machine.explicit.row (encode v u w b)) ↔ b=true := by
  rw [installed]
  constructor
  · rintro ⟨t,h⟩
    cases b
    · exact False.elim (Triple.blank _ _ ((detects _).mp h))
    rfl
  rintro rfl
  exact ⟨1025,(detects _).mpr (Triple.onset _).1⟩

theorem stream (v u w : Word) :
    let x := machine.explicit.row (encode v u w true)
    Tile.first x 1025 ∧ ∀j : Nat,
      let t := 17711+32915*j
      let o : Int := -6448-11798*↑j
      let m := (v.bit j).toNat+(u.bit j).toNat+(w.bit j).toNat
      (run x t o).toNat+2*(run x t (o+1)).toNat=m ∧
      run x (t+1) (o-1)=decide (m=0) ∧ run x (t+1) o=decide (m=1) ∧
      run x (t+1) (o+1)= !m.testBit 0 := by
  rw [installed]
  exact ⟨Triple.onset _,fun j => Triple.sequence _ j⟩

end Rule30.Succinct.Charge.Trio
