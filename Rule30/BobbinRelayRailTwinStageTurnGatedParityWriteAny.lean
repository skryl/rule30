import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteGroup

/-!
Different results always produce a split from equal old target values.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Any two distinct legal results cause different local writes, even
with arbitrary rear counts and guard bits. Each selected write occurs
again with its whole moving prefix, on both ordinary Rule 30 orbits. -/
theorem any {n i j k v : Nat} (a : i<2^n) (b : j<2^n) (d : k<2^n) (w : v<2^n)
    (e : Rear.cost j≤i) (f : Rear.cost v≤k)
    (g : i-Rear.cost j≠k-Rear.cost v) (c z : Bool) :
    let N := extent n
    let x := initial N i j c
    let y := initial N k v z
    let r := pulses N i j
    let s := pulses N k v
    ∃m<n,Digit m (i-Rear.cost j) (k-Rear.cost v) ∧
      Starts x r c ∧ Starts y s z ∧
      ∀L,123≤L → tap m+2≤L →
        let P := 2^margin N i j k v L
        Period x L P ∧ Period y L P ∧ Action x y r s m P := by
  have h : (i-Rear.cost j)%2^n≠(k-Rear.cost v)%2^n := by
    rw [Nat.mod_eq_of_lt (by omega : i-Rear.cost j<2^n),
        Nat.mod_eq_of_lt (by omega : k-Rear.cost v<2^n)]
    exact g
  obtain ⟨m,l,t⟩ := least h
  exact ⟨m,l,t,program a b d w e f l t c z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
