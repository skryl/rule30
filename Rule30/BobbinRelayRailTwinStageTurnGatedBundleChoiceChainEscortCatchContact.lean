import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchChase

/-!
The unique meeting of the new trajectories directly exposes parity on the same orbit. Even arrivals restore the full invariant.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {x : Row} {G d a c i n m t : Nat}

theorem dataBalance (g : 2≤G) (d a c i t : Nat) :
    fee G d a c i t+2*(c+a*t)=scale G*frames d a c i t+d*i := by
  have u := twice g c
  have v := credit g d a t
  rw [fee,Junction.pace,Nat.add_mul,frames,Nat.mul_add (scale G),Nat.mul_add (scale G)]
  omega

theorem clockBalance (g : 2≤G) (d i m : Nat) :
    spend G d i m+2*m=scale G*(2*d*i+m)+d*i := by
  have u := twice g m
  rw [spend,rate,Nat.add_mul,Nat.mul_assoc,Nat.mul_add]
  omega

theorem contact (g : 2≤G) (p : 0<d) :
    chase G d a c i t=guide G d i m ↔ t=i ∧ m=c+a*i := by
  have x := dataBalance g d a c i t
  have y := clockBalance g d i m
  obtain ⟨u,v⟩ := forms G d a c i t m
  rw [u,v,Balanced.same (by omega)]
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂] at x
    have q : m=c+a*t := by omega
    rw [q] at h₁
    obtain rfl := (steps p a c i t).mp h₁
    exact ⟨rfl,q⟩
  rintro ⟨rfl,rfl⟩
  have r := (steps p a c t t).mpr rfl
  rw [r] at x
  exact ⟨r,by omega⟩

def arrive (G d i n : Nat) := guide G d i (d/2*n)

theorem reports (h : Room M G) (g : Growing M) (s : Halves M)
    (v : 2≤G) (f : repeatable x M G i) (n : Nat) :
    let p := arrive G M.d i n
    Flow.Relay.move (shore x G) p 408=(n%2 != 0) ∧
    (n%2=0 → repeatable (Flow.Relay.move x p) M G n) := by
  have e := clockBalance v M.d i (M.d/2*n)
  rw [←Nat.mul_assoc 2 (M.d/2),show 2*(M.d/2)=M.d by have := s.1;omega] at e
  dsimp only [arrive]
  rw [(forms G M.d 0 0 i 0 (M.d/2*n)).2,←Tandem.shape]
  have y := atFrame (r:=2*M.d*i+M.d/2*n) (n:=M.d*n) (t:=Tandem.cost G*(2*M.d*i+M.d/2*n)+
      spend G M.d i (M.d/2*n)) h g f (Nat.le_add_right _ _) (by rw [Tandem.cycle,Nat.add_mul];omega)
  have a := parity M.pos s.1 i n
  refine ⟨y.1.trans ?_,fun b => y.2 (a.mpr b)⟩
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,bne_iff_ne]
  exact not_congr a

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
