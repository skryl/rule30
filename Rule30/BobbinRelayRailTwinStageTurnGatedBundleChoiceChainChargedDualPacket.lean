import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualDate

/-!
Each credit probe and companion sign probe can be launched in parallel.
The displacement between their samples exceeds light speed. The signals
meet one tick after the sign is read, at a common future cell. The actual
sign decides whether to wait a further d pulses before proceeding.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point tap localStep)

variable {M : Machine} {G i d a r k n : Nat} {x : Row} {u : Point}

def court (G d a r k n : Nat) :=
  Flow.Paths.join (probe G d a r k n) (6,0)

def pad (d : Nat) (s : Bool) : Point := (if s then 15*d else 0,0)

def post (d r : Nat) : Point :=
  (786+14850*lag d r+15*d,1120+21796*lag d r)

def notify (x : Row) (G d a r k : Nat) (u : Point) :=
  ∃n, First (fun t => tap x (probe G d a r k t)) n ∧
    u=Flow.Paths.join (court G d a r k n) (pad d (tap x (flag G d a r k n)))

theorem simultaneous (G d a r k n : Nat) :
    court G d a r k n=Flow.Paths.join (flag G d a r k n) (1,1) := by
  dsimp only [court,probe,flag,Flow.Paths.join,watch,second]
  apply Prod.ext <;> dsimp <;> omega

theorem neighbors (G d a r k n : Nat) :
    (flag G d a r k n).1=(probe G d a r k n).1+5 ∧
    (flag G d a r k n).2+1=(probe G d a r k n).2 := by
  dsimp only [probe,flag,Flow.Paths.join,watch,second];omega

theorem strides (G d a r k n : Nat) :
    probe G d a r k (n+1)=Flow.Paths.join (probe G d a r k n) (15*d,0) ∧
    flag G d a r k (n+1)=Flow.Paths.join (flag G d a r k n) (15*d,0) := by
  rw [probe,probe,flag,flag,outStride]
  dsimp only [Flow.Paths.join,Tag.Return.Needle.stamp]
  simp only [Nat.mul_zero,Nat.add_zero]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem localPair (d r : Nat) (s : Bool) :
    localStep (watch (lag d r)) ∧ localStep (second (lag d r)) ∧
    localStep (15*d,0) ∧ localStep (6,0) ∧ localStep (1,1) ∧
    localStep (pad d s) ∧ localStep (post d r) := by
  cases s <;> dsimp [localStep,watch,second,pad,post] <;> omega

theorem adjusted (M : Machine) (G i : Nat) :
    let a := (line M i).a
    let r := i%M.d
    Flow.Paths.join (court G M.d a r i (count M i)) (pad M.d (sign M i)) =
      Flow.Paths.join (output G M.d a r i (M.next i)) (post M.d r) := by
  dsimp only [court,probe,watch,post,count,sign,mark]
  by_cases e : (line M i).b=0
  · rw [if_pos e,bne_eq_false_iff_eq.mpr e,outStride]
    dsimp only [Flow.Paths.join,Tag.Return.Needle.stamp,pad]
    simp only [Nat.mul_zero,Nat.add_zero,Bool.false_eq_true,if_false]
    apply Prod.ext <;> dsimp <;> omega
  rw [if_neg e,bne_iff_ne.mpr e,Nat.add_zero]
  dsimp only [Flow.Paths.join,pad]
  apply Prod.ext <;> dsimp <;> omega

theorem sent (h : Room M G) (f : Live x M G i) :
    notify x G M.d (line M i).a (i%M.d) i u ↔
    u=Flow.Paths.join (output G M.d (line M i).a (i%M.d) i (M.next i))
      (post M.d (i%M.d)) := by
  have b := raw h f
  simp only [notify,earliest b.1,exists_eq_left,b.2,adjusted]

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
