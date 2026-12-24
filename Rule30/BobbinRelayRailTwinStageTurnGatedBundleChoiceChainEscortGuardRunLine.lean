import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunReturn

/-!
Every scan has exactly one return to the same external reference line. Unvisited opportunities on the line remain possible.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d G i n m : Nat}

theorem conservation (p : 0<d) (u : units d≤G) (i n m : Nat) :
    budget G d i n m+units d*m=scale G*frames d i n m+units d*i := by
  have e : (scale G*(2*d)-units d)*m+units d*m=scale G*(2*d*m) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (slack p u).2,Nat.mul_assoc]
  rw [budget,frames,Nat.mul_add,←e]
  omega

theorem shape (c : Clear d i n) (m : Nat) :
    frames d i n m+units d*i=beta d*n+2*d*m := by
  have h := account c
  unfold frames
  omega

theorem line (p : 0<d) (u : units d≤G) (v : 2≤G) (c : Clear d i n) :
    Spine.On G (place G d i n m) ↔ m=n := by
  rw [place,Spine.onLine (by omega)]
  have q := conservation p u i n m
  have t := shape c m
  have y : (scale G-1)*frames d i n m+frames d i n m=scale G*frames d i n m := by
    rw [←Nat.succ_mul,show (scale G-1).succ=scale G by unfold scale;omega]
  have a : units d*m=beta d*m+2*d*m := by rw [units,Nat.add_mul]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (amount d).2 (by omega)
  rintro rfl
  omega

theorem distance (c : Clear d i n) : frames d i n n=units d*(n-i) := by
  have e := shape c n
  have a : units d*n=beta d*n+2*d*n := by rw [units,Nat.add_mul]
  rw [Nat.mul_sub]
  omega

theorem phase {M : Machine} (c : Clear M.d i n) (l : i≤n) :
    Flow.after (cards M i) (frames M.d i n n)=cards M n := by
  let k := (M.d+1)*(n-i)
  have e : units M.d*(n-i)=2*(M.d*k+(n-i)) := by
    have t : units M.d=2*(M.d*(M.d+1)+1) := by
      rw [units,beta,Nat.mul_succ M.d M.d,Nat.mul_add,Nat.mul_add,Nat.mul_assoc 2 M.d]
      omega
    rw [t,Nat.mul_assoc 2,Nat.add_mul,Nat.one_mul,Nat.mul_assoc M.d]
  rw [distance c,e,after]
  apply cycle
  rw [Nat.add_assoc,Nat.sub_add_cancel l,Nat.add_comm,Nat.add_mul_mod_self_left]

theorem arrival (c : Clear d i n) (p : 0<d) (u : units d≤G) (v : 2≤G) :
    place G d i n n=Spine.beam G (units d*(n-i)) := by
  have t := (line p u v c (m:=n)).mpr rfl
  rw [place,Spine.onLine (by omega)] at t
  rw [place,t,distance c]
  rfl

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
