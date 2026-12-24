import Rule30.CouplerStripeIgnitionFlight

/-! An arbitrary number of separated deep commands can finish
before the first register crossing. The very same enclosure, with
both literal inputs low, has none in that interval. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Batch (x : Row) (k : Nat) : Nat → Nat → Prop
  | 0,_ => True
  | m+1,b => ∃t i : Nat,t+12≤b ∧ k+11≤t ∧ k≤i ∧ 2*i+k<t ∧
      Response x (4+t) i ∧ Batch x k m t

theorem batches (v : Mode) (k m : Nat) :
    ∃r,∀n a b : Nat,r≤b → b≤Forge.charge n a →
      ∀d q : Bool,(d || q)=true → Batch (device n a v d q) k m b := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ _ => trivial⟩
  | succ m ih =>
    obtain ⟨r,g⟩ := ih
    obtain ⟨u,f⟩ := common v (k+r)
    refine ⟨u,fun n a b l c d q h => ?_⟩
    obtain ⟨t,j,p,s,e,_,w⟩ := f d q h
    have z := received (by omega : t+12≤Forge.charge n a) w
    exact ⟨t,edge v d q t,by omega,by omega,by omega,by omega,z.1,
      g n a t (by omega) (by omega) d q h⟩

theorem switched (v : Mode) (k m : Nat) :
    ∃r,∀n a : Nat,r≤n → ∀d q : Bool,
      let x := device n a v d q
      Batch x k (m+1) (Forge.charge n a) ↔ run x 10 17=true := by
  obtain ⟨r,g⟩ := batches v k (m+1)
  refine ⟨r,fun n a l d q => ?_⟩
  dsimp only
  rw [(Valve.prelude n a v d q).2.2.2.2.2.1]
  constructor
  · rintro ⟨t,_,b,_,_,_,p,_⟩
    exact permitted (by omega : t+10≤Forge.charge n a) p.1
  exact g n a _ (Nat.le_trans l (fuel n a)) (Nat.le_refl _) d q

theorem together :
    ∃v : Mode,∀k m l : Nat,∃n : Nat,l≤Valve.count v n ∧ ∀f,
      let a := Valve.compiled n v f
      Valve.Operates n a v f ∧ ∀d q : Bool,
      let x := device n a v d q
      Batch x k (m+1) (Forge.charge n a) ↔ run x 10 17=true := by
  obtain ⟨v,h⟩ := Valve.unbounded
  refine ⟨v,fun k m l => ?_⟩
  obtain ⟨r,g⟩ := switched v k m
  obtain ⟨n,c⟩ := h (l+r)
  have b : Valve.count v n≤n := by
    have z := Valve.sum n
    obtain ⟨u,w⟩ := v
    rcases show u=0 ∨ u=1 by omega with e|e <;> subst u
    · change Valve.count 0 n≤n
      omega
    change Valve.count 1 n≤n
    omega
  exact ⟨n,by omega,fun f => ⟨Valve.operates _ _ _,g n _ (by omega)⟩⟩

end Rule30.WriteChain.Ignition
