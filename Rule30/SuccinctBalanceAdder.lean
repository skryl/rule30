import Rule30.SuccinctBalanceOperandSeed

/-! An independently encoded carry input. The fixed detector reports
the initial encounter. Two cells later contain the binary answer at
a fixed offset from that event, even beyond the stored tables. -/
namespace Rule30.Succinct.Charge.Double.Carry
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 3400
attribute [local irreducible] Rule30.run

def encode (v u : Word) (a : List Bool) (j : Nat) (c : Bool) :=
  c :: (number j ++ (v.code ++ (u.code ++ a)))

def machine : Loader where
  left := westSide
  right := eastSide
  compile
    | [] => ⟨0,.lit []⟩
    | c::s =>
      let (j,z) := readNumber s
      match Word.parse z.length z with
      | none => ⟨0,.lit []⟩
      | some (v,r) =>
        match Word.parse r.length r with
        | none => ⟨0,.lit []⟩
        | some (u,a) => seed v u a j (Quad.Pins.carryIn c)

theorem cost (v u : Word) (a : List Bool) (j : Nat) (c : Bool) :
    (encode v u a j c).length=v.code.length+u.code.length+a.length+2*j.log2+4 := by
  simp only [encode,List.length_cons,List.length_append,number_length]
  omega

theorem installed (v u : Word) (a : List Bool) (j : Nat) (c : Bool) :
    machine.explicit.row (encode v u a j c)=extra v u a j (Quad.Pins.carryIn c) := by
  rw [←Loader.equal,Loader.install]
  simp only [machine,encode,number_ok,Word.parse_ok v (u.code++a)
    (v.code++(u.code++a)).length (by simp),Word.parse_ok u a (u.code++a).length (by simp)]
  exact install _ _ _ _ _

theorem adder (v u : Word) (a : List Bool) (j : Nat) (c : Bool) :
    let x := machine.explicit.row (encode v u a j c)
    let t := 1025+29332*rank a
    let r := run x (t+21618*j+10775)
    let o : Int := -4304-7714*↑j
    Tile.first x t ∧ (r o).toNat+2*(r (o-1)).toNat=
      (v.bit (value a+j)).toNat+(u.bit (value a+j)).toNat+c.toNat := by
  dsimp only
  rw [installed,show 1025+29332*rank a+21618*j+10775=date a j+38 by unfold date;omega]
  exact ⟨begins _ _ _ _ _,full _ _ _ _ _⟩

end Rule30.Succinct.Charge.Double.Carry
