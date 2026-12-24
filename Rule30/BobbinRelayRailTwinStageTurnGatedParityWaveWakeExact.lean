import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeRising

/-!
The eventual period at each tap is minimal, including among non-dyadic candidates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {T p q : Nat}

theorem multiple (a : Regular x o d T p) (k : Nat) :
    Regular x o d T (p*k) := by
  induction k with
  | zero => simp [Regular]
  | succ k ih =>
    intro t l
    rw [Nat.mul_succ,←Nat.add_assoc,a _ (by omega),ih _ l]

theorem oddShift (a : Toggle x o d T p) (k : Nat) :
    Toggle x o d T (p*(2*k+1)) := by
  intro t l
  refine ⟨?_,(a t l).2⟩
  rw [Nat.mul_succ,←Nat.mul_assoc,Nat.mul_comm p 2,←Nat.add_assoc,
      (a _ (by omega)).1,multiple (restored a) k _ l]

theorem oddHit (k : Nat) (a : 0<q) (l : q<2*2^k) :
    ∃m n,q*m=2^k*(2*n+1) := by
  induction k generalizing q with
  | zero =>
    rw [Nat.pow_zero] at l
    exact ⟨1,0,by omega⟩
  | succ k ih =>
    by_cases even : q%2=0
    · rw [Nat.pow_succ] at l
      obtain ⟨m,n,e⟩ := ih (q:=q/2) (by omega) (by omega)
      refine ⟨m,n,?_⟩
      rw [show q=2*(q/2) by omega,Nat.mul_assoc,e,
          Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    exact ⟨2^(k+1),q/2,by rw [Nat.mul_comm q,show 2*(q/2)+1=q by omega]⟩

theorem exactPeriod {k : Nat} (h : Toggle x o d T (2^k)) (a : 0<q)
    (l : q<2*2^k) (s : Nat) : ¬Regular x o d s q := by
  intro e
  obtain ⟨m,n,g⟩ := oddHit k a l
  have b := multiple e m (max T s) (Nat.le_max_right _ _)
  rw [g,(oddShift h n _ (Nat.le_max_left _ _)).1] at b
  cases w : rail x o (max T s) d <;> simp [w] at b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
