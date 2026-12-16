import Rule30.PentaTollEyeLoad

/-! A specific growing input to the fixed universal interpreter.
Three instructions take the source from (X, 0) to (X+1, 0). -/
namespace Rule30.Penta.Toll.Eye
open DoubleRelay.Bobbin
open Triad (instanceFor)
set_option Elab.async false

def growing : Two.CM.Table := [.incX,.incY,.decY 0]
def stage (n : Nat) : Two.CM.State := ⟨0,n,0⟩

theorem emulate (p : Two.CM.Table) (s : Two.CM.State) (a : ¬ Two.CM.finished p s) :
    ∃k,0<k ∧ iterateSource (Two.step Universal.program) (instanceFor p s) k=
      instanceFor p (Two.CM.next p s) := by
  obtain ⟨k,l,b⟩ := Universal.transition (Two.CM.program p) (Two.CM.start p s)
    (fun e => a ((Two.CM.simulate p s).2.mp e))
  rw [(Two.CM.simulate p s).1] at b
  exact ⟨k,l,b⟩

theorem increment (n : Nat) :
    ∃k,0<k ∧ iterateSource (Two.step Universal.program) (instanceFor growing (stage n)) k=
      instanceFor growing (stage (n+1)) := by
  obtain ⟨j,a,h⟩ := emulate growing (stage n) (by change ¬3≤0;decide)
  obtain ⟨k,b,g⟩ := emulate growing ⟨1,n+1,0⟩ (by change ¬3≤1;decide)
  obtain ⟨m,c,f⟩ := emulate growing ⟨2,n+1,1⟩ (by change ¬3≤2;decide)
  refine ⟨j+(k+m),by omega,?_⟩
  rw [Two.Quotient.compose,h]
  change iterateSource (Two.step Universal.program) (instanceFor growing ⟨1,n+1,0⟩) (k+m)=_
  rw [Two.Quotient.compose,g]
  exact f

theorem arithmetic (p v : Nat) : v≤Universal.pack p v 0 0 0 0 := by
  rw [Universal.pack]
  simp only [Nat.pow_zero,Nat.mul_one]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<7)))
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=v)))
    (Nat.pow_le_pow_left (by decide) _)

theorem interpreterGrows : Grows (Station.machine growing (stage 0)) := by
  intro k
  have e (n : Nat) : ∃j,n≤j ∧
      iterateSource (Two.step Universal.program) (instanceFor growing (stage 0)) j=
        instanceFor growing (stage n) := by
    induction n with
    | zero => exact ⟨0,Nat.le_refl _,rfl⟩
    | succ n ih =>
      obtain ⟨j,l,h⟩ := ih
      obtain ⟨k,a,b⟩ := increment n
      exact ⟨j+k,by omega,by rw [Two.Quotient.compose,h,b]⟩
  obtain ⟨j,l,h⟩ := e k
  refine ⟨j,l,?_⟩
  change k≤(iterateSource (Two.step Universal.program) (instanceFor growing (stage 0)) j).x
  rw [h]
  exact arithmetic (Universal.data (Two.CM.program growing)) k

end Rule30.Penta.Toll.Eye
