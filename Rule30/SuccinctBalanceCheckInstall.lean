import Rule30.SuccinctBalanceCheckCells

/-! One nested-repetition seed gives the entire physical orbit between fixed backgrounds of periods one and 35. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
attribute [local irreducible] Rule30.run WriteChain.Switch.Register.right

def install (v : Word) (p q a b e : Bool) : Seed := ⟨-2054,body v p q a b e⟩

theorem outer (v : Word) (p q a b e : Bool) (i : Int) (l : 19+↑(extentOf v)≤i) :
    board (input v) p q a b e i=Wall.eastern 0 i :=
  Rings.Pilot.Route.Runner.Product.Checker.right _ _ _ _ l

theorem edgePhase (n : Nat) (i : Int) (l : 19+↑(145145*n:Nat)≤i) :
    eastSide.read ((i- -2054).toNat-(2053+(145145*n+20)))=Wall.eastern 0 i := by
  rw [rightBit,Wall.eastern,LampStop.Carrier29.east,LampStop.Carrier29.east]
  congr 1
  omega

theorem physically (v : Word) (p q a b e : Bool) :
    (install v p q a b e).row blank eastSide=board (input v) p q a b e := by
  funext i
  have g : (install v p q a b e).start= -2054 := rfl
  have d : (install v p q a b e).body=body v p q a b e := rfl
  rw [Seed.row,g,d]
  split
  next z => rw [blank_read,(extent (input v) p q a b e).1 _ z]
  simp only [bodySize]
  split
  next z =>
    by_cases l : i< -1
    · rw [leftBit v p q a b e (i- -2054).toNat (by omega),show (-2054:Int)+↑(i- -2054).toNat=i by omega]
    rw [show (i- -2054).toNat=2053+(i+1).toNat by omega]
    by_cases s : (i+1).toNat<extentOf v
    · rw [midBit v p q a b e (i+1).toNat s,show (-1:Int)+↑(i+1).toNat=i by omega]
    rw [show (i+1).toNat=extentOf v+((i+1).toNat-extentOf v) by omega,
      lastBit v p q a b e ((i+1).toNat-extentOf v) (by omega)]
    rw [show (-1:Int)+↑(extentOf v+((i+1).toNat-extentOf v):Nat)=i by omega]
  have l : 19+↑(extentOf v)≤i := by omega
  rw [outer v p q a b e i l]
  have size : extentOf v=145145*(pad (input v)).length := by
    rw [extentOf,Rings.Pilot.Route.Runner.Product.Checker.length,←Nat.mul_assoc]
  rw [size] at l ⊢
  exact edgePhase _ _ l

end Rule30.Succinct.Charge.Check.Compact
