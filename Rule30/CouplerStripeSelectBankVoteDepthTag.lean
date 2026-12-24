import Rule30.CouplerStripeSelectBankVoteDepthSource

/-! One literal word at t+3 through t+31 recognizes the launch
without any counter, previous observation, or supplied target rank. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def Launch (x : Row) := x 3=true ∧ Select.Match x 4 (Clock.tail true) 28

theorem spelling (x : Row) : Launch x ↔ Select.Match x 3 0x1bc5a7a7 29 := by
  have h : 0x1bc5a7a7 >>> 1=Clock.tail true := by decide
  constructor
  · rintro ⟨a,b⟩ i l
    cases i with
    | zero => exact a
    | succ i =>
      rw [show (3:Int)+↑(i+1:Nat)=4+↑i by omega,b i (by omega),←h,Nat.testBit_shiftRight,
        Nat.add_comm 1 i]
  intro g
  refine ⟨g 0 (by decide),?_⟩
  intro i l
  rw [←h,Nat.testBit_shiftRight,Nat.add_comm 1 i,show (4:Int)+↑i=3+↑(i+1:Nat) by omega,
    g _ (by omega)]

theorem lowBit (p : Bool) (n : Nat) : stage (base p) n 3=true ↔ n%2=0 := by
  have w := (Vote.forever p true true n).2.1
  change number (stage (base p) n 1) (stage (base p) n 3)=(number p true+n*3)%4 at w
  cases e : stage (base p) n 3 <;> rw [e] at w <;> simp [number] at w ⊢ <;> omega

theorem launches (p : Bool) (t : Nat) :
    Launch (right (base p) t) ↔ t%4096=0 := by
  have g : Loaded (base p) true p true true := Vote.launch p true true
  rw [Launch,Clock.suffix g]
  change (_ ∧ true=true ∧ t%2048=0) ↔ _
  constructor
  · rintro ⟨a,_,e⟩
    have u := lowBit p (t/2048)
    rw [stage,show 2048*(t/2048)=t by omega,a] at u
    have := u.mp rfl
    omega
  intro e
  have a := (lowBit p (t/2048)).mpr (by omega)
  rw [stage,show 2048*(t/2048)=t by omega] at a
  exact ⟨a,rfl,by omega⟩

end Rule30.WriteChain.Select.Bank.Vote.Depth
