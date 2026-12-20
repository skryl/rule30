import Rule30.LampStopMeterLiveIntervene

/-!
Changing one particular generated parity check can start or suppress
an all-time stationary alarm. The entire excess is the number of high
checks, so the effect has a closed form for any selected stream length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 18000000

namespace Field.Machine.Finite.Beacon.Parity
open Dispatch (Selected)
variable {p q : Bits} {k d : Nat}

private theorem lower (a b : Bits) (k : Nat) (c : Bool) :
    39*k≤(Dispatch.follow (script a b) k c).pulses := by
  induction k generalizing c with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Dispatch.follow]
    have s := ih ((script a b k).act c).data
    have q : 31≤((script a b k).act c).pulses := by
      change 31≤22+(Charge.toll (b k) (c ^^ a k)+0)
      unfold Charge.toll
      omega
    dsimp only
    omega

def switched (p q a b : Bits) (k d : Nat) :=
  Dispatch.diagnostic (check p q a b (k+d)) (age a b k d) (site a b k d+266)
    (!(bit a k (d+1) && b k))

theorem causal (a b : Bits) (h : Selected p q (k+d)) :
    run (check p q a b (k+d)) (age a b k d) (site a b k d+266)=(bit a k (d+1) && b k) ∧
    (Cap.hit (switched p q a b k d) ↔ shifted a b k d=35+39*(k+d)) := by
  have u := Dispatch.feeding (k:=k) (toggle a) b (fun _ => Dispatch.idle) h (by omega)
  rw [ready,show Dispatch.chargeEdge 382 0 k=port k by unfold Dispatch.chargeEdge Dispatch.edge port;omega] at u
  simp only [Dispatch.leaving,Dispatch.compose,Dispatch.idle,Nat.zero_add] at u
  let c := bit a k (d+1)
  let m := (Dispatch.follow (script a b) k c).pulses
  have l : 35+39*(k+d)≤prior a b k d+Charge.toll (!b k) c+m := by
    have t : 39*k≤m := lower a b _ _
    unfold prior Charge.toll
    omega
  have r := Cap.live u.1 u.2.1 u.2.2 l
  obtain ⟨v,w⟩ := (unique (first a b h) _ _).mp (readout a b h).result
  have s : prior a b k d+Charge.toll (!b k) c+m=shifted a b k d := by
    rw [w] at v
    unfold m c shifted Charge.toll
    unfold due Charge.toll at v
    dsimp only
    omega
  have t : Charge.moment (prior a b k d)=age a b k d := by unfold Charge.moment Charge.base prior age;omega
  have z : Charge.pin (port k+266) (prior a b k d)=site a b k d+266 := by
    rw [Charge.pin,Dispatch.site,t,site]
    omega
  rw [←s,switched,←z,←t]
  exact r

/-- If this is the only generated high, changing this one cell changes
the all-time decision from silent to active. -/
theorem remove (a b : Bits) (h : Selected p q (k+d)) (v : bit a k (d+1)=true)
    (l : b k=true) (u : total a b 0 (k+d+1)=1) :
    ¬Cap.rings (check p q a b (k+d)) ∧ Cap.hit (switched p q a b k d) := by
  rw [detect _ _ _ _ _ h.2.2,←predicate,u,(causal a b h).2]
  simp [shifted,count,u,v,l]

/-- With no generated highs, a change on an open gate suppresses the alarm. -/
theorem add (a b : Bits) (h : Selected p q (k+d)) (v : bit a k (d+1)=true)
    (u : total a b 0 (k+d+1)=0) :
    Cap.rings (check p q a b (k+d)) ∧ ¬Cap.hit (switched p q a b k d) := by
  have l : b k=false := by
    cases g : b k
    · rfl
    have e := (predicate a b (k+d)).mp u k (by omega) g
    rw [show k+d-k=d by omega,v] at e
    contradiction
  rw [detect _ _ _ _ _ h.2.2,←predicate,u,(causal a b h).2]
  simp [shifted,count,u,v,l,h.1,h.2.1]

end Field.Machine.Finite.Beacon.Parity
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
