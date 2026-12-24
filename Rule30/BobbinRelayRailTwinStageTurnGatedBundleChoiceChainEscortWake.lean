import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFixed

/-!
Eastern binary records at spaced candidate views. No bound on the input width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {x : Row} {j a b : Int} {m t : Nat}

def record (x : Row) (j : Int) : Nat → Nat
  | 0 => 0
  | n+1 => (x (j+1)).toNat+2*record x (j+1) n

theorem limit (x : Row) (j : Int) (n : Nat) :
    record x j n < 2^n := by
  induction n generalizing j with
  | zero => simp [record]
  | succ n ih =>
    rw [record,Nat.pow_succ]
    have e := ih (j+1)
    cases x (j+1) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem unpack (e : record x a m=record x b m) (u : Int) (l : 0<u) (r : u≤↑m) :
    x (a+u)=x (b+u) := by
  induction m generalizing a b u with
  | zero => omega
  | succ m ih =>
    rw [record,record] at e
    have v : x (a+1)=x (b+1) ∧ record x (a+1) m=record x (b+1) m := by
      cases p : x (a+1) <;> cases q : x (b+1) <;>
        simp only [p,q,Bool.toNat_true,Bool.toNat_false] at e <;>
        simp only [Bool.false_eq_true,Bool.true_eq_false,true_and,false_and] <;> omega
    by_cases y : u=1
    · rw [y];exact v.1
    have z := ih v.2 (u-1) (by omega) (by omega)
    rwa [show a+1+(u-1)=a+u by omega,show b+1+(u-1)=b+u by omega] at z

theorem duplicate (x : Row) (j : Int) (m : Nat) :
    ∃a b : Int,j≤a ∧ a<b ∧ b≤j+↑(2^m : Nat) ∧
      ∀u : Int,0<u → u≤↑m → x (a+u)=x (b+u) := by
  obtain ⟨u,v,l,w,h⟩ := Cascade.duplicate (2^m) (fun k => record x (j+k) m)
    (fun _ => limit ..)
  exact ⟨j+u,j+v,by omega,by omega,by omega,unpack h⟩

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
