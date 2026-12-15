import Rule30.CompassQueueFlarePortPin
import Rule30.CompassQueueFlarePortResult

/-! On an unchanged Switch trajectory the two inputs are free to
test at every rejected contact. Replacing the entire upper half
at one of those times is a separate counterfactual trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Pulse (Word)
open Relay (tape)

theorem ordinary (w : Word) : ¬Veto (Switch.code.row w) (site 0) := by
  apply normal
  have v := fundamental w 0 (.inl (by omega)) (site 0+10) (by decide)
  exact v.trans (by decide)

theorem controls (w : Word) (j : Nat) (e : ∀ u≤11*j+9,
    ¬pulse (run (Switch.code.row w) u) (site 0)) :
    Pin (run (Switch.code.row w) (11*j+10)) (site 0) ∧
    ¬pairLow (run (Switch.code.row w) (11*j+10)) (site 0) := by
  have h := connected w
  apply recurring h _ (.inr (ordinary w))
  apply h.quiet.mpr
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l z
    exact e _ (by omega) (h.start ⟨z,fun i hi => ih _ hi (by omega)⟩).1

theorem all (w : Word) (e : ¬rings (Switch.code.row w)) (j : Nat) :
    Pin (run (Switch.code.row w) (11*j+10)) (site 0) ∧
    ¬pairLow (run (Switch.code.row w) (11*j+10)) (site 0) :=
  controls _ _ (fun i _ => (forever e i).1)

theorem runUp (m j : Nat) (l : j<35+19*Switch.depth m) :
    Pin (run (Switch.code.row (tape m true)) (11*j+10)) (site 0) ∧
    ¬pairLow (run (Switch.code.row (tape m true)) (11*j+10)) (site 0) :=
  controls _ _ (fun i hi => (long m).2 i (by omega))

theorem runOn (m j : Nat) :
    Pin (run (Switch.code.row (tape m false)) (11*j+10)) (site 0) ∧
    ¬pairLow (run (Switch.code.row (tape m false)) (11*j+10)) (site 0) :=
  all _ (Switch.quiet m) j

theorem testUpper {x y : Row} (h : Pin x (site 0)) (g : ∀ i<17,y i=x i) :
    (first y 30 ↔ y 17=false ∧ y 18=false) ∧
    ((y 17=true ∨ y 18=true) → Rest (Rule30.step y) (site 0) ∧
      ∀ t,first y t → 41≤t) := by
  have p := h.fresh (y:=y) g
  refine ⟨p.response,fun b => ?_⟩
  have v : ¬pairLow y (site 0) := by
    rintro ⟨l,r⟩
    change y 17=false at l
    change y 18=false at r
    simp [l,r] at b
  exact ⟨p.rest v,p.deferred v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
