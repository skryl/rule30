import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWindow

/-!
Successive four-tick samples visit every n-bit word exactly once in a block of length two to the n, independently of the phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T t n : Nat}

theorem cover (h : Drifted x o T) (l : since x o T n≤t) (w : Tape) :
    ∃k<2^n,∀i<n,read x o T (t+4*k) i=w i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i g => by omega⟩
  | succ n ih =>
    rw [since] at l
    obtain ⟨k,u,g⟩ := ih (by omega)
    rw [Nat.pow_succ]
    by_cases a : read x o T (t+4*k) n=w n
    · refine ⟨k,by omega,?_⟩
      intro i e
      rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|y
      · exact a
      exact g i y
    have b := roll h (n:=n) (t:=t+4*k) (by omega)
    refine ⟨k+2^n,by omega,?_⟩
    intro i e
    rw [Nat.mul_add,←Nat.add_assoc,←interval]
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|y
    · rw [b.2]
      cases u : read x o T (t+4*k) i <;> cases v : w i <;> simp [u,v] at a ⊢
    rw [b.1 _ y,g _ y]

theorem split {q : Nat} (u : 0<q) (e : q<2^n) :
    ∃i<n,∃m,q=2^i*(2*m+1) := by
  induction n generalizing q with
  | zero => rw [Nat.pow_zero] at e;omega
  | succ n ih =>
    by_cases k : q%2=0
    · rw [Nat.pow_succ] at e
      obtain ⟨i,r,m,a⟩ := ih (q:=q/2) (by omega) (by omega)
      refine ⟨i+1,by omega,m,?_⟩
      calc
        q=2*(q/2) := by omega
        _=2^(i+1)*(2*m+1) := by rw [a,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
    exact ⟨0,by omega,q/2,by rw [Nat.pow_zero,Nat.one_mul];omega⟩

theorem distinct (h : Drifted x o T) (l : since x o T n≤t)
    (j k : Nat) (d : j<k) (e : k<j+2^n) :
    ∃i<n,read x o T (t+4*j) i≠read x o T (t+4*k) i := by
  obtain ⟨i,a,m,g⟩ := split (n:=n) (q:=k-j) (by omega) (by omega)
  have u := ready l i a
  have v : due T (period i) (address x o T i)≤t+4*j := by
    unfold readyAt at u;omega
  have f := (oddShift (taps h i).2.2.2 m _ v).1
  rw [show t+4*j+period i*(2*m+1)=t+4*k by
    rw [interval,Nat.mul_assoc,←g];omega] at f
  refine ⟨i,a,?_⟩
  rw [read,read,f]
  cases rail _ _ _ _ <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
