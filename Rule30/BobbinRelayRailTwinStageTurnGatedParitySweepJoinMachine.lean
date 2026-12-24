import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinVerdict

/-!
The two readers start co-located, split and meet again exactly on a zero or a specified equality. Both remain independent.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- No time or width input to either transition function. -/
def zeroRow (n i j : Nat) (c : Bool) := seedAt (n+1) i j n c

def queryRow (n i j a : Nat) (c : Bool) :=
  seedAt (n+2) (i+(2^(n+1)-a)) j n c

variable {n i j a : Nat}

theorem zero (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (c : Bool) :
    Outcome (zeroRow n i j c) (j != 0) c (i-Rear.cost j=0) := by
  have u : i<2^(n+1) := by rw [Nat.pow_succ];omega
  have v : j<2^(n+1) := by rw [Nat.pow_succ];omega
  have e := Nat.mod_eq_of_lt (by omega : i-Rear.cost j<2^n)
  have l : (i-Rear.cost j)%2^n=0 → (i-Rear.cost j)%2^(n+1)=0 := by
    rw [e,Nat.mod_eq_of_lt (by omega : i-Rear.cost j<2^(n+1))]
    exact id
  have z := launchTest u v h (Nat.lt_succ_self n) l c
  rw [e] at z
  exact z

theorem equal (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (d : a<2^n) (c : Bool) :
    Outcome (queryRow n i j a c) (j != 0) c (i-Rear.cost j=a) := by
  let y := i+(2^(n+1)-a)
  have b : 2^(n+1)=2^n*2 := Nat.pow_succ _ _
  have b' : 2^(n+2)=2^(n+1)*2 := Nat.pow_succ 2 (n+1)
  have u : y<2^(n+2) := by unfold y;omega
  have v : j<2^(n+2) := by omega
  have e : (y-Rear.cost j)%2^n=0 ↔ i-Rear.cost j=a := by
    rw [show y-Rear.cost j=i-Rear.cost j+(2^n-a)+2^n by unfold y;omega,Nat.add_mod_right]
    exact shifted (by omega) d
  have l : (y-Rear.cost j)%2^n=0 → (y-Rear.cost j)%2^(n+1)=0 := by
    intro t
    have k := e.mp t
    rw [show y-Rear.cost j=2^(n+1) by unfold y;omega,Nat.mod_self]
  have z := launchTest u v (by unfold y;omega) (by omega : n<n+2) l c
  rw [e] at z
  exact z

theorem startSame (x : Row) :
    (reader x 0).1= -951 ∧ (pilot x 0).1= -951 :=
  ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
