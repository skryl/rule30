import Rule30.CouplerStripeQuartetCarryAcross
import Rule30.CouplerStripeQuartetCarryShort
import Rule30.CouplerStripeQuartetCarryCascade

/-! For any one loaded row, one time displacement makes every
controller from a chosen rank onward perform distinct writes to
equal old targets, and then select opposite memory actions. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge.Bank (installed span dest deeper)

variable {x : Row} {s n m r : Nat} {w : Nat → Bool} {q : Bool}

theorem eachRank (h : installed x s n w q) (a : m≤r)
    (u : Nat) (b : time x s r≤u) :
    let j : Int := ↑(dest x s r)
    ∃i,u≤i ∧ i<u+2*span r ∧ Split x x j j i (i+span m) ∧
      (Retains x j (i+1) ↔ ¬Retains x j (i+span m+1)) := by
  have d : ¬2*span r ∣ span m := by
    intro v
    have z := Nat.le_of_dvd (Strip.Head.Train.Compare.Order.Bridge.Bank.lapse m) v
    have y : span m≤span r := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) a)
    have l := Strip.Head.Train.Compare.Order.Bridge.Bank.lapse r
    omega
  obtain ⟨i,c,l,p⟩ := (newEngine h r).offset (r+2)
    (by rw [scale,Nat.pow_succ 2 (r+1),Nat.mul_comm]) (span m) d u b
  exact ⟨i,c,l,p,p.choose.1⟩

theorem arbitrarilyFar (h : installed x s n w q) (m j t : Nat) :
    ∃r i,m<r ∧ j<dest x s r ∧ t<i ∧
      Split x x (dest x s r) (dest x s r) i (i+span m) ∧
      (Retains x (dest x s r) (i+1) ↔ ¬Retains x (dest x s r) (i+span m+1)) := by
  have a (r : Nat) : r≤dest x s r := by
    induction r with
    | zero => omega
    | succ r ih => have e := deeper h r;omega
  let r := m+j+1
  obtain ⟨i,c,_,p⟩ := eachRank h (r:=r) (m:=m) (by unfold r;omega)
    (time x s r+t+1) (by omega)
  exact ⟨r,i,by unfold r;omega,Nat.lt_of_lt_of_le (by unfold r;omega) (a r),by omega,p⟩

end Rule30.WriteChain.Quartet
