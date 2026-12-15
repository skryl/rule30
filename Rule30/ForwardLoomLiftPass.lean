import Rule30.ForwardLoomLiftFrame

/-! Exact progress through any number of inserted layers.
These statements apply to every word of U, D and E symbols. -/
namespace Rule30.SparseTag.Lift
open Depth (Walk)

variable (xs : Line) (d r : Nat)

def stage := atPhase 0 (stream (raise d xs))
def delay := 14*((raise d xs).length-(raise r xs).length)

theorem grows (h : r≤d) : (raise r xs).length≤(raise d xs).length := by
  rw [width,width]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem next : Walk (stage xs (d+1)) (14*(raise d xs).length) (stage xs d) := by
  have a := Depth.Walk.pass (shrinks (raise d xs))
  rw [lineSize,←show raise (d+1) xs=space (raise d xs) from rfl,width,Nat.pow_succ',
    Nat.mul_assoc] at a
  rw [width]
  rw [show 14*(2^d*xs.length)=7*(2*(2^d*xs.length)) by omega]
  exact a

theorem contact (l : r≤d) : Walk (stage xs d) (delay xs d r) (stage xs r) := by
  induction d with
  | zero =>
    rw [show r=0 by omega,delay,Nat.sub_self,Nat.mul_zero]
    exact Walk.refl _
  | succ d ih =>
    by_cases h : r=d+1
    · rw [h,delay,Nat.sub_self,Nat.mul_zero]
      exact Walk.refl _
    have e : delay xs (d+1) r=14*(raise d xs).length+delay xs d r := by
      have g := grows xs d r (by omega)
      rw [width,width] at g
      rw [delay,delay,width,width,width,Nat.pow_succ',Nat.mul_assoc]
      omega
    rw [e]
    exact (next xs d).compose (ih (by omega))

theorem reach {s c : State} {k : Nat} (w : Walk s k c) : Reaches s ↔ Reaches c := by
  constructor
  · rintro ⟨i,e⟩
    have h : k≤i := Nat.le_of_not_lt (fun a => w.2 _ a e)
    refine ⟨i-k,?_⟩
    change Mark (At c _)
    rw [←w.1,←plus,Nat.add_sub_of_le h]
    exact e
  rintro ⟨i,e⟩
  refine ⟨k+i,?_⟩
  change Mark (At s _)
  rw [plus,w.1]
  exact e

theorem transparent : Live 0 (raise d xs) ↔ Live 0 xs := reach (contact xs d 0 (by omega))

end Rule30.SparseTag.Lift
