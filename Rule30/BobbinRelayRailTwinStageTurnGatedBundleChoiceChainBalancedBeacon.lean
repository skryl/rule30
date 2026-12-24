import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedScan

/-!
A second meeting uses the same strides for all opcodes. Its timing
sets a whole-period return for the unscaled successor.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point localStep)
variable {G d k n t m : Nat}

def gap (d : Nat) := 3*d-1
def sweep (d : Nat) := pitch (gap d)

def dock (G d : Nat) := beat G d (scale G*d)
def beacon (G d m : Nat) := Flow.Paths.join (lead G (gap d) 0 m) (dock G d)
def guide (G d k t : Nat) := Flow.Paths.join (tail G (gap d) 0 k t) (dock G d)

theorem wide (p : 0<d) : 0<gap d ∧ sweep d=3*d ∧ pitch d<sweep d := by
  dsimp only [gap,sweep,pitch]
  omega

theorem launchedGuide (G d k : Nat) :
    beacon G d 0=dock G d ∧ guide G d k 0=Flow.Paths.join (gate G k) (dock G d) := by
  rw [beacon,guide,(start G (gap d) 0 k).1,(start G (gap d) 0 k).2]
  simp [Flow.Paths.join]

theorem guiding (G d t k : Nat) :
    beacon G d (t+1)=Flow.Paths.join (beacon G d t)
      (beat G (sweep d) (slope G (gap d) 0)) ∧
    guide G d k (t+1)=Flow.Paths.join (guide G d k t)
      (beat G (gap d) (speed G (gap d) 0)) := by
  rw [beacon,guide,(steps G (gap d) 0 t k).1,(steps G (gap d) 0 t k).2]
  exact ⟨Charged.Dual.shift ..,Charged.Dual.shift ..⟩

theorem docked (g : 0<G) (p : 0<d) :
    guide G d k t=beacon G d m ↔ k=m ∧ k=t := by
  rw [guide,beacon,Charged.Dual.identical,cross g (wide p).1 (Nat.zero_le G)]

def fare (G d : Nat) := scale G*d-1
def travel (d k n : Nat) := sweep d*k+d+d*n
def spent (G d k n : Nat) := slope G (gap d) 0*k+scale G*d+fare G d*n
def main (G d k n : Nat) :=
  Flow.Paths.join (beacon G d k) (beat G (d*n) (fare G d*n))

theorem aligned (p : 0<d) (k n : Nat) :
    travel d k n=d*(3*k+1+n) := by
  rw [travel,(wide p).2.1,Nat.mul_add d,Nat.mul_succ,←Nat.mul_assoc d 3,Nat.mul_comm d 3]

theorem enough (g : 0<G) (p : 0<d) : d≤fare G d ∧ fare G d+1=scale G*d := by
  have y := Nat.mul_le_mul_right d (show 2≤scale G by unfold scale;omega)
  unfold fare
  omega

theorem debited (g : 0<G) (p : 0<d) (n : Nat) :
    fare G d*n+n=scale G*(d*n) := by
  rw [←Nat.succ_mul,Nat.succ_eq_add_one,(enough g p).2,Nat.mul_assoc]

theorem arrival (G d k n : Nat) :
    main G d k n=beat G (travel d k n) (spent G d k n) := by
  rw [main,beacon,dock,lead,sum,sum]
  rfl

theorem solvent (g : 0<G) (p : 0<d) (k n : Nat) :
    spent G d k n+n=k+scale G*travel d k n := by
  have y := debited g p n
  have h := straight g (Nat.zero_le G) (gap d) k
  rw [Nat.zero_mul] at h
  rw [travel,spent,sweep,Nat.mul_add,Nat.mul_add]
  omega

theorem advancing (g : 0<G) (p : 0<d) (k n : Nat) :
    0<(main G d k n).1 := by
  have l : 0<travel d k n := by unfold travel;omega
  have u := Nat.mul_pos g (Nat.mul_pos (show 0<4 by decide) l)
  rw [arrival]
  dsimp only [beat,Tag.Return.Needle.stamp]
  omega

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
