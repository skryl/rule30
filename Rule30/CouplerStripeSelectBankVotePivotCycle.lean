import Rule30.CouplerStripeSelectBankVotePivotState

/-! One return complements the phase and flips the
payload exactly when the new phase is high. Two returns
complement the payload for either initial phase. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y : Row} {a b c d e : Bool}

theorem common (h : State x b c) (g : State y b d) : Shared (-12) x y := by
  intro i l
  by_cases p : i= -12
  · rw [p,h.phase,g.phase]
  exact (h.fixed _ (by omega)).trans (g.fixed _ (by omega)).symm

theorem transfer (h : State x b c) (g : State y b d)
    (v : State (right y 32768) a e) : State (right x 32768) a (c ^^ d ^^ e) := by
  have s := common h g
  have u : Shared ((-13)+1) x y := by rw [show (-13:Int)+1= -12 by decide];exact s
  have f := Switch.Register.flip (i:= -13) u 32768
  rw [h.payload,g.payload,v.payload] at f
  refine ⟨fun i l => (s.after 32768 i (by omega)).trans (v.fixed _ l),
    (s.after 32768 _ (by decide)).trans v.phase,?_⟩
  exact (show ∀a b c d : Bool,(a ^^ d)=(b ^^ c) → a=(b ^^ c ^^ d) by decide) _ _ _ _ f

theorem next (h : State x b c) : State (right x 32768) (!b) (c ^^ !b) := by
  cases b
  · have z := transfer h plain stages.1
    rw [Bool.xor_false] at z
    exact z
  have z := transfer h stages.1 stages.2
  simpa only [Bool.not_true,Bool.xor_true,Bool.not_not,Bool.xor_false] using z

def turn (n : Nat) := 65536*n+32768
def ask (n : Nat) := 65536*n+65536

theorem visit (h : State x false c) (n : Nat) :
    State (right x (65536*n)) false (Depth.bit c n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Switch.Register.start,show Depth.bit c 0=c by simp [Depth.bit,Depth.odd]]
    exact h
  | succ n ih =>
    rw [show 65536*(n+1)=65536*n+32768+32768 by omega,
      Switch.Register.add,Switch.Register.add,Depth.nextBit]
    have z := next (next ih)
    simpa only [Bool.not_false,Bool.not_true,Bool.xor_false,Bool.xor_true] using z

theorem atTurn (h : State x false c) (n : Nat) :
    State (right x (turn n)) true (!Depth.bit c n) := by
  rw [turn,Switch.Register.add]
  have z := next (visit h n)
  simpa only [Bool.not_false,Bool.xor_true] using z

theorem atAsk (h : State x false c) (n : Nat) :
    State (right x (ask n)) false (!Depth.bit c n) := by
  have z := visit h (n+1)
  rw [Depth.nextBit,Nat.mul_succ] at z
  exact z

end Rule30.WriteChain.Select.Bank.Vote.Pivot
