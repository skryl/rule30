import Rule30.CopperGuardSharpConfirm

/-! The preceding lock is acquired without the gate position,
clock phase or first low index. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

open GuardFar (Quiet)
variable {x : Row} {r z : Tape} {t d n : Nat} {i s a b : Int}

theorem position (e : Quiet x a t) (l : i-↑n≤a) (w : 3≤d) (u : d≤n) :
    lock (record x i t) n d ↔ t%11=0 ∧ i-↑d=a := by
  rw [locked w]
  have g := before (k:=t/11) e.1 (fun j c => e.2 j (by omega))
  have r := e.2 (t/11) (by omega)
  have y := hold g.1 (fun f => r (g.2.1.mp f)) (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at y
  constructor
  · intro f
    apply pin (t:=t%11) ⟨y,?_⟩ (by omega) l (by omega) f
    intro p
    unfold Low at r
    rw [show 11*(t/11)=t by omega] at r
    simpa using r
  rintro ⟨v,p⟩
  rw [p,show t=11*(t/11) by omega]
  exact located g.1

theorem visit (e : Quiet x a t) (l : i-↑n≤a) (w : a+3≤i) :
    confirm n (record x i t)=true ↔ t%11=0 ∧ Low x a (t/11+1) := by
  rw [confirm,decide_eq_true_eq]
  constructor
  · intro f
    obtain ⟨d,g⟩ := Classical.not_forall.mp f
    obtain ⟨u,p,q⟩ := Classical.not_not.mp g
    obtain ⟨c,b⟩ := (position e l u (by omega)).mp p
    rw [raw u,b] at q
    exact ⟨c,by rw [Low,show 11*(t/11+1)=t+11 by omega];exact q⟩
  rintro ⟨u,p⟩ f
  apply f ⟨(i-a).toNat,by omega⟩
  have b : 3≤(i-a).toNat := by omega
  have q : i-↑(i-a).toNat=a := by omega
  refine ⟨b,(position e l b (by omega)).mpr ⟨u,q⟩,?_⟩
  dsimp only
  rw [raw b,q,show t+11=11*(t/11+1) by omega]
  exact p

end Rule30.Copper.GuardSharp
