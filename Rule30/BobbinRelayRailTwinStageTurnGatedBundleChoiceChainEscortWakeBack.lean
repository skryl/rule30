import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWake

/-!
Recover the western bit from its future along the outermost light ray and a finite eastern record.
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

variable {x : Row} {a b : Int} {T R : Nat}

theorem zone {L H : Int} (e : ∀u,L<u → u≤H → x (a+u)=x (b+u))
    (t : Nat) (k : Int) (l : L<k-t) (h : k+t≤H) :
    Rule30.run x t (a+k)=Rule30.run x t (b+k) := by
  induction t generalizing k with
  | zero => exact e _ (by omega) (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.step,Rule30.step,
      Int.add_sub_assoc,Int.add_sub_assoc,Int.add_assoc a k,Int.add_assoc b k,
      ih (k-1) (by omega) (by omega),ih k (by omega) (by omega),ih (k+1) (by omega) (by omega)]

private theorem invert (a b c d : Bool) : localRule a c d=localRule b c d → a=b := by
  decide +revert +kernel

theorem recover (e : ∀u,0<u → u≤↑(2*T:Nat) → x (a+u)=x (b+u))
    (v : Rule30.run x T (a+T)=Rule30.run x T (b+T)) : x a=x b := by
  induction T with
  | zero => simpa [Rule30.run] using v
  | succ t ih =>
    have c := zone e t (↑t+1) (by omega) (by omega)
    have d := zone e t (↑t+1+1) (by omega) (by omega)
    rw [Rule30.run,Rule30.step,Rule30.step,
      show a+↑(t+1:Nat)-1=a+t by omega,show b+↑(t+1:Nat)-1=b+t by omega,
      show a+↑(t+1:Nat)+1=a+(↑t+1+1) by omega,show b+↑(t+1:Nat)+1=b+(↑t+1+1) by omega,
      show a+↑(t+1:Nat)=a+(↑t+1) by omega,show b+↑(t+1:Nat)=b+(↑t+1) by omega,c,d] at v
    apply ih (fun u l r => e _ l (by omega))
    exact invert _ _ _ _ v

def Covers (x : Row) (T R : Nat) (z : Int) := ∀i≤z,Flow.view x T R i=x i

theorem reproduce {z : Int} (e : Covers x T R z) (u : 0<R) (w : R≤2*T)
    (l : a+R≤z) (v : b+R≤z)
    (p : ∀i,0<i → i≤↑(2*T:Nat) → x (a+i)=x (b+i)) : x a=x b := by
  apply recover p
  have s := (e (a+R) l).trans ((p R (by omega) (by omega)).trans (e (b+R) v).symm)
  rw [Flow.view,Flow.view,show a+R+T-↑R=a+↑T by omega,
    show b+R+T-↑R=b+↑T by omega] at s
  exact s

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
