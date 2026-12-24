import Rule30.CouplerStripeSelectBankVotePivotTable

/-! The physical prefix at every return includes two
literal cells at offsets −12 and −13. All cells strictly west
of these cells remain unrestricted. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Packed (x : Row) (w : Nat) := ∀i : Nat,x (-13+↑i)=w.testBit i

structure State (x : Row) (b c : Bool) : Prop where
  fixed : Shared (-11) x (Depth.base true)
  phase : x (-12)=b
  payload : x (-13)=c

theorem initial : Packed (Depth.base true) 0x1bc5a7a76000 := by
  intro i
  rw [show 0x1bc5a7a76000=word true true true true <<< 13 by decide +kernel,
    Nat.testBit_shiftLeft,Depth.base,seed]
  by_cases h : 13≤i
  · rw [decide_eq_true h,Bool.true_and,if_pos (by omega),
      show (-13+↑i:Int).toNat=i-13 by omega]
  rw [decide_eq_false h,Bool.false_and,if_neg (by omega)]

theorem plain : State (Depth.base true) false false :=
  ⟨fun _ _ => rfl,Depth.origin _ _ (by decide),Depth.origin _ _ (by decide)⟩

variable {x : Row} {w : Nat}

theorem move (g : Packed x w) : Packed (right x 32768) (Select.evolve w 32768) := by
  intro i
  exact Select.sound (show Select.Match x (-13) w (i+2*32768+1) from fun j _ => g j)
    32768 i (by omega)

theorem state (g : Packed x w) (h : w >>> 2=0x1bc5a7a76000 >>> 2) :
    State x (w.testBit 1) (w.testBit 0) := by
  refine ⟨?_,g 1,g 0⟩
  intro i l
  have m := congrArg (fun z : Nat => z.testBit (i+11).toNat) h
  simp only [Nat.testBit_shiftRight] at m
  rw [show i= -13+↑(2+(i+11).toNat:Nat) by omega,g,initial,m]

theorem stages :
    State (right (Depth.base true) 32768) true true ∧
    State (right (right (Depth.base true) 32768) 32768) false true := by
  have f := move initial
  rw [outward] at f
  have g := move f
  rw [home] at g
  exact ⟨state f (by decide),state g (by decide)⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot
