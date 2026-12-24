import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedLoop
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleLag

/-!
A signed physical transfer. Wait a bounded number of records inside the
payment slot. Payments zero and one now have exactly the same observed
credit. A separate rear sign distinguishes them.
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

open Tag.Return.Needle
open Flow.Paths (Point tap)

variable {M : Machine} {d G r z i : Nat}

def Room (M : Machine) (G : Nat) := Fits M G ∧ 2*M.d≤G

def lag (d r : Nat) := 2*d-r-1
def mark (b : Nat) := if b=0 then 1 else 0
def count (M : Machine) (i : Nat) := M.next i + mark (line M i).b
def sign (M : Machine) (i : Nat) := (line M i).b != 0

def watch (z : Nat) : Point := (780+14850*z,1120+21796*z)
def second (z : Nat) : Point := (785+14850*z,1119+21796*z)

def probe (G d a r k n : Nat) :=
  Flow.Paths.join (output G d a r k n) (watch (lag d r))
def flag (G d a r k n : Nat) :=
  Flow.Paths.join (output G d a r k n) (second (lag d r))

theorem phase (h : Room M G) (i : Nat) : lag M.d (i%M.d)≤G := by
  have t := h.2
  unfold lag;omega

/-- At any bounded delay behind the midpoint, count what has physically
drained from the rear and what the front has earned in that interval. -/
theorem physical (h : Fits M G) (k : Nat) (v : z≤G) :
    let w := record M (k%(2*M.d))
    let y := Tag.Return.start G k+G+z
    Flow.state (stock M G) 0 y=w+1-z ∧
    Flow.earned (stock M G) 0 y=G*k+max z (w+1) := by
  have f := room h _ (Nat.mod_lt k (width M))
  have l := Tag.Return.part (k:=k) (w:=record M (k%(2*M.d))) rfl
    (Tag.Return.every (room h) (width M) k) (G+z) (by omega)
  dsimp only at l ⊢
  rw [Nat.add_assoc (Tag.Return.start G k) G z,stock,l.1,l.2.1,
    Tag.Return.left,Tag.Return.paid,if_neg (by omega),if_neg (by omega)]
  split <;> omega

theorem bill (u : r<d) (b x : Nat) :
    let w := d*(b+1)-(r+1)
    let z := lag d r
    (w+1-z != 0)=(b != 0) ∧
    credit (x+max z (w+1)) (w+1-z)=x+(w+1)+d*mark b := by
  cases b with
  | zero =>
    dsimp only [lag,credit,mark]
    rw [Nat.mul_one,show d-(r+1)+1-(2*d-r-1)=0 by omega]
    simp only [beq_self_eq_true,Bool.toNat_true,if_true,Nat.mul_one]
    rw [Nat.max_eq_left (by omega)]
    exact ⟨trivial,by omega⟩
  | succ b =>
    dsimp only [lag,credit,mark]
    rw [Nat.mul_succ,Nat.mul_succ]
    have h : d*b+d+d-(r+1)+1-(2*d-r-1)≠0 := by omega
    rw [bne_iff_ne.mpr h,bne_iff_ne.mpr (Nat.succ_ne_zero _),
      beq_eq_false_iff_ne.mpr h,if_neg (Nat.succ_ne_zero _)]
    rw [Nat.max_eq_right (by omega)]
    simp

theorem slot (M : Machine) (i : Nat) :
    record M ((step M.d*i+1)%(2*M.d))=payment M i := by
  have e : step M.d*i+1=(2*i+1)+2*M.d*i := by rw [step,Nat.add_mul];omega
  rw [e,Nat.add_mul_mod_self_left,(paired M i).2]

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
