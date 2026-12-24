import Rule30.BobbinRelayRailTwinStageTurnGatedParityTransfer

/-!
Each successive d operand contributes to the parity. With the very last d held high,
the boundary cell at the end of the switch equals parity of all prior zero operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Bits := Nat → Bool

def commands (u : Bits) : Program := fun j => ⟨false,u j⟩
def weight (u : Bits) : Nat → Nat
  | 0 => 0
  | j+1 => weight u j+(u j).toNat

theorem valid (b : Bool) (u : Bits) (k : Nat) : Legal ⟨0,b⟩ (commands u) k := by
  intro j _
  apply Classical.byContradiction
  intro h
  exact Bool.false_ne_true (Value.bad _ _ |>.mp h).2.2

theorem total (b : Bool) (u : Bits) (k : Nat) :
    result b (commands u) (k+1)=⟨weight u (k+1),!u k⟩ := by
  induction k with
  | zero =>
    rw [result,stateAt,stateAt,commands,weight,weight]
    cases u 0 <;> cases b <;> rfl
  | succ k ih =>
    unfold result at *
    rw [stateAt,ih]
    change (Value.mk _ _).next ⟨false,u (k+1)⟩=⟨weight u (k+1)+(u (k+1)).toNat,!u (k+1)⟩
    cases u (k+1) <;> first | exact (Value.table _ _).1 | exact (Value.table _ _).2.1

theorem arbitrary (b : Bool) (u : Bits) (k : Nat) :
    let r := 91*(k+1)+weight u (k+1)
    Switch (initial b (commands u) (k+1)) (date r) (address (k+1) r)
      (carry (odd r) (!u k)) := by
  have h := transfer (valid b u (k+1))
  simp only [count,total] at h
  exact h

theorem xor (b : Bool) (u : Bits) (k : Nat) (last : u k=true) :
    let r := 91*(k+1)+weight u (k+1)
    Rule30.run (initial b (commands u) (k+1)) (date r+2) (address (k+1) r)=
      odd (k+weight u k) := by
  have y := (arbitrary b u k).2.2.2.1
  refine y.trans ?_
  rw [last,odd,odd,weight,last,Bool.toNat_true,
    show (91*(k+1)+(weight u k+1))%2=(k+weight u k)%2 by omega]
  simp [carry]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
