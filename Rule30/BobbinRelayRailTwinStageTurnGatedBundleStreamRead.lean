import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamRun

/-!
Shared direct front and inverse rear samples for all legal prefixes.
The inverse readings have ordinary Rule 30 dates on the same ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def frontTime (B k r : Nat) := 2098+15*B+1770*k+15*r
def rearTime (D k r : Nat) := 28+date (D+2619*k) (15*(35+21*k+r)+1)
def bit (y : Row) (k t : Nat) := Rule30.run y t (↑t-↑(2594+2619*k : Nat))

variable {x : Tape} {n B i j k r D : Nat} {a : Bool} {f : Script} {v : Nat → Registers}

theorem sample (x : Tape) (n k t : Nat) :
    bit (Double.config x n) k t=steps x t (n+3001+2619*k) := by
  rw [bit,Double.translate,←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

theorem front (p : Reread.Ready x n (B+i) j a (stock f)) (h : Correct i j f v k) (u : r≤(v k).1) :
    bit (Double.config x n) k (frontTime B k r)=(r != (v k).1) := by
  have t := (program p h).1
  rw [show cut n k=n+3001+2619*k+1 by unfold cut;omega] at t
  have e := forward_sample (r:=B+138+118*k+r) t (by omega)
  rw [run_eq,←steps_add] at e
  rw [sample,show frontTime B k r=28+15*(B+138+118*k+r) by unfold frontTime;omega,e]
  apply Bool.eq_iff_iff.mpr
  simp

theorem inverse (p : Reread.Ready x n (B+i) j a (stock f)) (h : Correct i j f v k)
    (u : r≤(v k).2) :
    passes (steps x 28) (15*(35+21*k+r)+1) (n+3001+2619*k)=(r==(v k).2) := by
  have t := (program p h).2
  rw [show cut n k=n+3001+2619*k+1 by unfold cut;omega] at t
  have e := rear_sample (r:=35+21*k+r) t (by omega)
  rw [e]
  apply Bool.eq_iff_iff.mpr
  simp

theorem rear (p : Reread.Ready x n (B+i) j a (stock f)) (h : Correct i j f v k)
    (u : r≤(v k).2) (d : n+3002≤D) (w : 526+15*j≤D) :
    bit (Double.config x n) k (rearTime D k r)=(r==(v k).2) := by
  have e := (account h).2
  have l := bound f k
  have y : 15*(35+21*k+r)+1≤D+2619*k := by omega
  rw [sample,rearTime,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  exact inverse p h u

theorem dateEq (w : 526+15*j≤D) (h : Correct i j f v k) (u : r≤(v k).2) :
    rearTime D k r=2^(D+2619*k)-(498+315*k+15*r) := by
  have e := (account h).2
  have l := bound f k
  have q := Nat.lt_two_pow_self (n:=D+2619*k)
  unfold rearTime date
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
