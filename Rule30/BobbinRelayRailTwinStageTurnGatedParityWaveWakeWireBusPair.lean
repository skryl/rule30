import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBus

/-!
Each previous delayed reading is an independently variable input coordinate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

variable {x : Row} {o : Int} {T t n : Nat}

theorem unique (h : Drifted x o T) (l : since x o T n≤t) (δ : Nat → Nat)
    (j k : Nat) (a : j<2^n) (b : k<2^n)
    (e : ∀i<n,draw x o T t δ j i=draw x o T t δ k i) : j=k := by
  by_cases q : j<k
  · obtain ⟨i,u,v⟩ := separated h l δ j k q (by omega)
    exact False.elim (v (e i u))
  by_cases r : k<j
  · obtain ⟨i,u,v⟩ := separated h l δ k j r (by omega)
    exact False.elim (v (e i u).symm)
  omega

theorem paired (h : Drifted x o T) (l : since x o T n≤t) (δ : Nat → Nat)
    (i : Nat) (a : i<n) :
    ∃f,Paired f (2^n) ∧
      ∀k,Opposite (draw x o T t δ (f k)) (draw x o T t δ k) n i := by
  let v := draw x o T t δ
  have e (k : Nat) : ∃j<2^n,Opposite (v j) (v k) n i :=
    covers h l δ (Write.flip (v k) i)
  let f := fun k => Classical.choose (e k)
  have r (k : Nat) : f k<2^n ∧ Opposite (v (f k)) (v k) n i :=
    Classical.choose_spec (e k)
  refine ⟨f,?_,fun k => (r k).2⟩
  intro k u
  refine ⟨(r k).1,?_,?_⟩
  · intro g
    have x := (opposite (r k).2 a).1
    rw [g] at x
    cases z : v k i <;> simp [z] at x
  apply unique h l δ _ _ (r (f k)).1 u
  intro j b
  change v (f (f k)) j=v k j
  rw [(r (f k)).2 j b]
  by_cases c : j=i
  · rw [Write.flip,if_pos c,(r k).2 j b,Write.flip,if_pos c,Bool.not_not]
  rw [Write.flip,if_neg c,(r k).2 j b,Write.flip,if_neg c]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
