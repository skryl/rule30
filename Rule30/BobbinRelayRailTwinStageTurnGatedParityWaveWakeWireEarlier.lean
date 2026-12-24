import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWirePhase

/-!
A difference at the first unequal tap is present at earlier departure times too, provided the relevant prefix has settled by then.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

variable {x : Row} {o : Int} {T t s n i j k : Nat}

theorem first (h : Drifted x o T) (u : since x o T n≤t) (v : since x o T n≤s)
    (a : i<n) (e : Opposite (Table x o T t j) (Table x o T t k) n i) :
    (∀m<i,Table x o T s j m=Table x o T s k m) ∧
    Table x o T s j i≠Table x o T s k i := by
  have b := opposite e a
  have r (m : Nat) (l : m≤n) :
      (∀g<m,Table x o T t j g=Table x o T t k g) ↔
        ∀g<m,Table x o T s j g=Table x o T s k g :=
    (align h (Nat.le_trans (since_le l) u) j k).trans
      (align h (Nat.le_trans (since_le l) v) j k).symm
  have y := (r i (by omega)).mp (fun g l => b.2 g (by omega) (by omega))
  refine ⟨y,?_⟩
  intro z
  have w : ∀g<i+1,Table x o T s j g=Table x o T s k g := by
    intro g l
    by_cases q : g=i
    · rw [q,z]
    exact y g (by omega)
  have d := (r _ (by omega)).mpr w i (by omega)
  rw [b.1] at d
  cases q : Table x o T t k i <;> simp [q] at d

theorem sameMask {a b c d : Bool}
    (e : a≠b) (h : (a ^^ c)≠(b ^^ d)) : c=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
