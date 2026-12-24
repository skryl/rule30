import Rule30.CouplerStripeSelectBankVotePivotCycle

/-! Across four consecutive phases the two control
cells realize all four pairs on every tick. Their OR masks
therefore have odd parity. The adjacent bit returns exactly
after four phases, independent of its own input. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y z w : Row} {b c d : Bool}

theorem oppositePhase (h : State x false c) (g : State y true d) (t : Nat) :
    right y t (-12)=(!right x t (-12)) := by
  have e : Shared ((-12)+1) y x := fun i l =>
    (g.fixed _ (by omega)).trans (h.fixed _ (by omega)).symm
  have m := Switch.Register.flip (i:= -12) e t
  rw [h.phase,g.phase] at m
  exact (show ∀p q : Bool,(p ^^ q)=(true ^^ false) → p=(!q) by decide) _ _ m

theorem oppositeInput (h : State x b c) (g : State y b (!c)) (t : Nat) :
    right y t (-13)=(!right x t (-13)) := by
  have e : Shared ((-13)+1) y x := fun i l => common g h _ (by omega)
  have m := Switch.Register.flip (i:= -13) e t
  rw [h.payload,g.payload] at m
  exact (show ∀b p q : Bool,(p ^^ q)=((!b) ^^ b) → p=(!q) by decide) _ _ _ m

def parity (x y z w : Row) := x (-14) ^^ y (-14) ^^ z (-14) ^^ w (-14)

theorem toggle (h : State x false c) (g : State y true d)
    (f : State z false (!c)) (r : State w true (!d)) (t : Nat) :
    parity (right x t) (right y t) (right z t) (right w t)=Depth.bit (parity x y z w) t := by
  induction t with
  | zero => simp [Depth.bit,Depth.odd]
  | succ t ih =>
    rw [Depth.nextBit,←ih]
    have z0 := oppositePhase h g t
    have z1 := oppositePhase f g t
    have z2 := oppositePhase h r t
    have z3 : right z t (-12)=right x t (-12) := Bool.not_inj (z1.symm.trans z0)
    unfold parity
    rw [Switch.Register.advance,Switch.Register.advance,Switch.Register.advance,
      Switch.Register.advance,show (-14:Int)+1= -13 by decide,show (-14:Int)+2= -12 by decide,
      oppositeInput h f,oppositeInput g r,z0,z2,z3]
    exact (show ∀i j k l p q b : Bool,
      ((i ^^ (p || b)) ^^ (j ^^ (q || !b)) ^^
        (k ^^ (!p || b)) ^^ (l ^^ (!q || !b)))=(!(i ^^ j ^^ k ^^ l)) by decide) _ _ _ _ _ _ _

theorem adjacent (h : State x false c) :
    right (right (right (right x 32768) 32768) 32768) 32768 (-14)=x (-14) := by
  have g := next h
  have f := next g
  have r := next f
  simp only [Bool.not_false,Bool.not_true,Bool.xor_true,Bool.xor_false] at g f r
  have z := toggle h g f r 32768
  rw [Depth.bit,show Depth.odd 32768=false by decide,Bool.xor_false] at z
  exact (show ∀a b c d e : Bool,(a ^^ b ^^ c ^^ d)=(e ^^ a ^^ b ^^ c) → d=e by decide)
    _ _ _ _ _ z

end Rule30.WriteChain.Select.Bank.Vote.Pivot
