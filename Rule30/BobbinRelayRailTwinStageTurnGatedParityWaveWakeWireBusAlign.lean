import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusPair

/-!
The frames agreeing on an earlier prefix do not depend on the delay vector.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

variable {x : Row} {o : Int} {T t n : Nat}

/-- The same shift in time acts by a bijection on the lower words.
This does not assert that the stored order is ordinary binary order. -/
theorem residue (h : Drifted x o T) (u : since x o T n≤t) (δ : Nat → Nat) (k : Nat) :
    ∀i<n,draw x o T t δ k i=draw x o T t δ (k%2^n) i := by
  intro i l
  have e : Regular x o (address x o T i) (since x o T n) (4*2^n) :=
    fun _ a => cycle h a i l
  have z := multiple e (k/2^n) (t+δ i+4*(k%2^n)) (by omega)
  have w : t+δ i+4*(k%2^n)+4*2^n*(k/2^n)=t+δ i+4*k := by
    rw [Nat.mul_assoc 4, Nat.add_assoc,←Nat.mul_add,Nat.mod_add_div]
  rw [w] at z
  exact z

theorem aligned (h : Drifted x o T) (u : since x o T n≤t) (δ : Nat → Nat) (j k : Nat) :
    (∀i<n,draw x o T t δ j i=draw x o T t δ k i) ↔ j%2^n=k%2^n := by
  constructor
  · intro a
    apply unique h u δ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    intro i l
    rw [←residue h u δ j i l,←residue h u δ k i l,a i l]
  intro e i l
  rw [residue h u δ j i l,residue h u δ k i l,e]

theorem equalities (h : Drifted x o T) (u : since x o T n≤t) (δ ε : Nat → Nat)
    (j k : Nat) :
    (∀i<n,draw x o T t δ j i=draw x o T t δ k i) ↔
    (∀i<n,draw x o T t ε j i=draw x o T t ε k i) := by
  rw [aligned h u,aligned h u]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
