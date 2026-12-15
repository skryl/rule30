import Rule30.DoubleScheduleMask

/-! A width requested from the moving counter reader. -/
namespace Rule30.Double.Depth

def residue (k : Nat) (s : State) : State :=
  ⟨s.a,s.b%((4*2^k : Nat) : Int),s.c%((4*2^k : Nat) : Int)⟩

def start (c : Nat) : State := ⟨0,0,c⟩

theorem residue_blocks (m : Mask.Table) (s : State) (k : Nat) (t q : Int) :
    residue k (Mask.atTime m s (t+↑(64*2^k:Nat)*q)) =
      residue k (Mask.atTime m s t) := by
  let w := ((4*2^k : Nat):Int)
  have e : ↑(64*2^k:Nat)*q=32*(2*((2^k:Nat):Int)*q) := by
    rw [Int.natCast_mul,← Int.mul_assoc,← Int.mul_assoc]
    rfl
  rw [← Mask.atTime_add,e,Mask.atTime_block]
  have g (x : Int) (i j : Int) (h : 2*i=4*j) :
      (x-i*(2*((2^k:Nat):Int)*q))%w=x%w := by
    have d : i*(2*((2^k:Nat):Int)*q)=w*(j*q) := by
      unfold w
      rw [Int.natCast_mul,← Int.mul_assoc,← Int.mul_assoc,
        Int.mul_comm i 2,h,Int.mul_assoc 4 j,Int.mul_comm j,← Int.mul_assoc,Int.mul_assoc]
      rfl
    rw [d,Int.sub_eq_add_neg,← Int.mul_neg,Int.add_mul_emod_self_left]
  unfold residue; dsimp only
  rw [g _ 30 15 rfl,g _ 16 8 rfl]

theorem residue_period (m : Mask.Table) (s : State) (k : Nat) (t : Int) :
    residue k (Mask.atTime m s (t+↑(64*2^k : Nat))) =
      residue k (Mask.atTime m s t) := by
  simpa using residue_blocks m s k t 1

end Rule30.Double.Depth
