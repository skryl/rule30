import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireTransfer

/-!
At any two sufficiently late starting ticks, a given pair of four-tick shifts agrees on exactly the same lower prefixes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

variable {x : Row} {o : Int} {T t n : Nat}

theorem since_le {m : Nat} (l : m≤n) : since x o T m≤since x o T n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [since]
    exact Nat.le_trans ih (Nat.le_max_left _ _)

/-- The same shift in time acts by a bijection on the lower words.
This does not assert that the stored order is ordinary binary order. -/
theorem residue (h : Drifted x o T) (u : since x o T n≤t) (k : Nat) :
    ∀i<n,Table x o T t k i=Table x o T t (k%2^n) i := by
  intro i l
  have e : Regular x o (address x o T i) (since x o T n) (4*2^n) :=
    fun _ a => cycle h a i l
  have z := multiple e (k/2^n) (t+4*(k%2^n)) (by omega)
  have w : t+4*(k%2^n)+4*2^n*(k/2^n)=t+4*k := by
    rw [Nat.mul_assoc 4, Nat.add_assoc,←Nat.mul_add,Nat.mod_add_div]
  rw [w] at z
  exact z

theorem align (h : Drifted x o T) (u : since x o T n≤t) (j k : Nat) :
    (∀i<n,Table x o T t j i=Table x o T t k i) ↔ j%2^n=k%2^n := by
  constructor
  · intro a
    apply Write.injective h u _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    intro i l
    rw [←residue h u j i l,←residue h u k i l,a i l]
  intro e i l
  rw [residue h u j i l,residue h u k i l,e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
