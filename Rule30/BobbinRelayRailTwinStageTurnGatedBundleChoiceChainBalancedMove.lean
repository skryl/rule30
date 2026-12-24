import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFrame

/-!
Complementary presets vary the register inside each frame while
returning the rear to zero at fixed time, gain and ray displacement.
The entire western program consists of a repeated sequence of cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

variable {M : Machine} {G k : Nat}

def Fresh (M : Machine) (G k : Nat) :=
  Ready (bank M G) (base G k) (scale G*k) (G*(4*k))

def leading (M : Machine) (G k : Nat) :=
  scale G*k+G+(2*G-weight M k)

theorem opSlot (h : Room M G) (k : Nat) :
    Slot (bank M G) (base G k) G (direct G (Charged.opcode M k)) := by
  simpa [arm,issue] using one h k (j:=0) (by decide)

theorem paySlot (h : Room M G) (k : Nat) :
    Slot (bank M G) (arm G k 2) G (direct G (payment M k)) := by
  simpa [issue] using one h k (j:=2) (by decide)

theorem paid (h : Room M G) (x : Fresh M G k) :
    Ready (bank M G) (arm G k 2) (leading M G k) (G*(4*k)+G+G) := by
  have t := cleanDirect (h.2 k).1 x (opSlot h k)
  have b : Slot (bank M G) (base G k+(G+G)) G (adjust G (weight M k)) := by
    simpa [arm,issue] using one h k (j:=1) (by decide)
  have c := cleanAdjust (show 0<weight M k by unfold weight;omega) (h.2 k).2.1 t b
  rw [show arm G k 2=base G k+(G+G)+(G+G) by rw [arm];omega]
  exact c

theorem step (h : Room M G) (x : Fresh M G k) : Fresh M G (k+1) := by
  have p := cleanDirect (h.2 k).2.2 (paid h x) (paySlot h k)
  rw [←further] at p
  have b : Slot (bank M G) (arm G k 3) G (adjust G (G+1-weight M k)) := by
    simpa [issue] using one h k (j:=3) (by decide)
  have u := (h.2 k).2.1
  have w : 0<weight M k := by unfold weight;omega
  have q := cleanAdjust (by omega) (by omega) p b
  rw [←further,full] at q
  have f : leading M G k+G+(2*G-(G+1-weight M k))=scale G*(k+1) := by
    rw [Nat.mul_succ,leading,scale]
    omega
  have a : G*(4*k)+G+G+G+G=G*(4*(k+1)) := by rw [Nat.mul_succ,Nat.mul_add];omega
  rw [f,a] at q
  exact q

theorem complete (h : Room M G) (k : Nat) : Fresh M G k := by
  induction k with
  | zero => simp [Fresh,Ready,base,Flow.state,Flow.earned,Tag.Return.fuel]
  | succ k ih => exact step h ih

theorem periodic (h : Room M G) (z : Nat) :
    Flow.film (bank M G) 0 (45279*(G*(4*M.d))+z)=Flow.film (bank M G) 0 z := by
  have t := Flow.tailAt (bank M G) 0 (base G M.d)
  have m := complete h M.d
  have b : Flow.distance (bank M G) (base G M.d)=45279*(G*(4*M.d)) := by
    rw [(Tag.Return.motion ..).2,m.2.2,base,Nat.add_mul]
    omega
  have l := repeats h 1
  rw [Nat.mul_one] at l
  rw [b,m.1,l] at t
  exact congrFun t z

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
