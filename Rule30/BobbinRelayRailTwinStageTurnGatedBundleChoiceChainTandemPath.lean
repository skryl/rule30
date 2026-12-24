import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemPeriod

/-!
Bounded causal strides for each path, including both serial-read handoffs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {G d a c z w : Nat}

def stepOut (d j : Nat) := 1+d*(8*j)
def stepScan (d j : Nat) := 2*d-1+d*(4*j)
def push (G d s v : Nat) := point G (s+v) (cycle G*s+d)
def extraDrift (d : Nat) (b : Bool) (j : Nat) := if b then d*j else d*j+d*j

private theorem close {G a b c d : Nat} (u : a=c) (v : b=d) : point G a b=point G c d :=
  by rw [u,v]

theorem driftStep (g : 2≤G) (d k : Nat) (b : Bool) :
    let j := jump (coarse G) k
    outward G d (k+1)=outward G d k+stepOut d j ∧
    drift G d b (k+1)=drift G d b k+extraDrift d b j := by
  have e := rising (coarse G) k (Tag.Return.Needle.grow (positive g).2.2 (Nat.le_succ _))
  dsimp only
  constructor
  · rw [outward,outward,extra,extra,stepOut,e,Nat.mul_add,Nat.mul_add];omega
  cases b <;> simp only [drift,extraDrift,Bool.false_eq_true,if_false,if_true,e,Nat.mul_add] <;> omega

theorem motion (g : 2≤G) (d k : Nat) (b : Bool) :
    let j := jump (coarse G) k
    out G d (k+1)=Flow.Paths.join (out G d k) (push G d (stepOut d j) 0) ∧
    clockOut G d b (k+1)=Flow.Paths.join (clockOut G d b k)
      (push G d (stepOut d j) (extraDrift d b j)) := by
  obtain ⟨x,y⟩ := driftStep g d k b
  dsimp only
  rw [out,out,clockOut,clockOut,push,push,sum,sum,seen,seen,depart,depart,x,y,
    Nat.mul_add,Nat.mul_succ]
  constructor <;> apply close <;> omega

theorem scanStep (g : 2≤G) (p : 0<d) (a c k t : Nat) :
    reach G d a c k (t+1) = reach G d a c k t+stepScan d (jump (wheel G d a c) t) ∧
    wheel G d a c (t+1)=wheel G d a c t+jump (wheel G d a c) t := by
  have h := (positive g).2.2
  have e := rising (wheel G d a c) t (Nat.add_le_add
    (Tag.Return.Needle.grow h (Nat.le_succ _))
    (Tag.Return.Needle.grow (Nat.mul_pos p h) (by rw [Nat.mul_succ];omega)))
  refine ⟨?_,e⟩
  rw [reach,reach,scan,scan,e,stepScan,Nat.mul_succ,Nat.mul_add,Nat.mul_add];omega

theorem motionBack (g : 2≤G) (p : 0<d) (a c k t : Nat) (b : Bool) :
    let j := jump (wheel G d a c) t
    track G d a c k (t+1)=Flow.Paths.join (track G d a c k t) (push G d (stepScan d j) (d*j)) ∧
    probe G d b a c k (t+1)=Flow.Paths.join (probe G d b a c k t) (push G d (stepScan d j) 0) := by
  obtain ⟨x,y⟩ := scanStep g p a c k t
  dsimp only
  rw [track,track,probe,probe,push,push,sum,sum,common,common,x,y,Nat.mul_succ]
  simp only [Nat.mul_add]
  constructor <;> apply close <;> omega

theorem safe (G d j : Nat) (b : Bool) :
    localStep (push G d (stepOut d j) 0) ∧
    localStep (push G d (stepOut d j) (extraDrift d b j)) ∧
    localStep (push G d (stepScan d j) (d*j)) ∧
    localStep (push G d (stepScan d j) 0) := by
  have y : ∀s,cost G*s≤cycle G*s+d := by intro s;rw [cycle,Nat.add_mul];omega
  refine ⟨localPoint (by omega) (y _),localPoint ?_ (y _),localPoint ?_ (y _),
    localPoint (by omega) (y _)⟩
  · rw [stepOut,Nat.mul_left_comm d 8 j,extraDrift]
    split <;> omega
  rw [stepScan,Nat.mul_left_comm d 4 j];omega

theorem settleSafe (g : 2≤G) (d x : Nat) : localStep (settle G d x) :=
  localPoint (by omega) (delay g d x).1

theorem settleLink (g : 2≤G) (p : 0<d) (z₁ : 0<z) (z₂ : z≤G) (w₁ : w<G) (x : Nat) :
    Junction.link (Junction.slot G z w) (settle G d x) := by
  obtain ⟨V,e⟩ := Nat.exists_eq_add_of_le (delay g d x).1
  rw [settle,e,shape]
  exact Junction.toLaunch (Nat.lt_of_lt_of_le p (cover g d x).1) z₁ z₂ w₁ _

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
