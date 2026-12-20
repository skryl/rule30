import Rule30.BobbinRelayRailTwentyThreeArrayBoard
import Rule30.RayPeriod

/-!
In a finite eastern installation, the 23-step subsequence on any
right-moving ray sees every bit of its full trace. Thus a nonconstant
ray cannot keep perfect 23-step time forever. The bound below is an
existence certificate. Actual first departure can be much earlier.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
open Ruler
variable {x : Row} {p j : Int} {k : Nat}

def period (k : Nat) := 2^(11*k)
def jump (k : Nat) := (1+22*period k)/23

theorem residue (k : Nat) : period k%23=1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [period,Nat.mul_succ,Nat.pow_add,←period,Nat.mul_mod,ih]

theorem jump_eq (k : Nat) : 23*jump k=1+22*period k := by
  have := residue k
  unfold jump; omega

theorem later {x : Row} {p j : Int} {k : Nat} (h : ∀ i≥p, x i=false) (l : p-2*k≤j)
    (t d : Nat) : Ruler.frame x (t+23*(d*jump k)) j=Ruler.frame x (t+d) j := by
  have r (u : Nat) : frame x (u+period k) j=frame x u j := by
    have b : k<2^(10*k) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n:=10*k))
    rw [period,show 11*k=10*k+k by omega]
    exact RayPeriod.blank h k (10*k) b _ j l
  have m (n : Nat) : frame x (t+d+n*period k) j=frame x (t+d) j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,r,ih]
  rw [Nat.mul_left_comm 23 d,jump_eq,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.add_assoc]
  exact m _

theorem difference (h : ∀ i≥p,x i=false) (l : p-2*k≤j) (t d : Nat)
    (e : frame x (t+d) j≠frame x t j) :
    ∃u≤d*jump k, frame x (t+23*u) j≠frame x t j ∧
      ∀v<u,frame x (t+23*v) j=frame x t j := by
  let a := fun u : Nat => frame x (t+23*u) j != frame x t j
  obtain ⟨w,r,b⟩ := Odometer.first_spec a (d*jump k)
  refine ⟨_,w,?_,?_⟩
  · intro z
    have f : a (Odometer.first a (d*jump k))=false := by simp [a,z]
    have g := b f
    rw [g,later h l] at z
    exact e z
  intro v hv
  simpa [a,Odometer.blank] using r v hv

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
