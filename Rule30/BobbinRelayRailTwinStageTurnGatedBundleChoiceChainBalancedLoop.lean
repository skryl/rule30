import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedPort

/-!
Unique visits and an exact external alarm for the residue table,
with all sample coordinates interpreted on one Rule 30 orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point)

variable {M : Machine} {G i n : Nat} {x : Row} {p q : Point}

/-- External returns relative to the initial row. -/
inductive Visit : Row → Nat → Nat → Nat → Point → Prop
  | first {x G d} : Visit x G d 0 (0,0)
  | next {x G d k p q} : route x G d p →
      Visit (Flow.Relay.move x p) G d k q → Visit x G d (k+1) (Flow.Paths.join p q)

theorem total (h : Room M G) (f : Active x M G i) (n : Nat) :
    ∃p,Visit x G M.d n p := by
  induction n generalizing i x with
  | zero => exact ⟨_,.first⟩
  | succ n ih =>
    obtain ⟨p,v⟩ := firstRoute h f
    obtain ⟨q,u⟩ := ih (returned h f v).2
    exact ⟨_,.next v u⟩

theorem invariant (h : Room M G) (f : Active x M G i) (w : Visit x G M.d n p) :
    n≤p.1 ∧ Active (Flow.Relay.move x p) M G (iterateSource M.next i n) := by
  induction n generalizing i x p with
  | zero =>
    cases w
    change 0≤0 ∧ Active (Flow.view _ 0 0) _ _ i
    rw [Flow.startView]
    exact ⟨Nat.le_refl 0,f⟩
  | succ n ih =>
    cases w with
    | next v a =>
      have u := returned h f v
      obtain ⟨l,b⟩ := ih u.2 a
      rw [←Flow.Relay.joined]
      exact ⟨by dsimp only [Flow.Paths.join];have := u.1;omega,b⟩

theorem unique (h : Room M G) (f : Active x M G i) (w : Visit x G M.d n p)
    (u : Visit x G M.d n q) : p=q := by
  induction n generalizing i x p q with
  | zero => cases w;cases u;rfl
  | succ n ih =>
    cases w with
    | next a b =>
      cases u with
      | next c e =>
        obtain rfl := single h f a c
        rw [ih (returned h f a).2 b e]

def detects (x : Row) (G d : Nat) :=
  ∃n p, Visit x G d n p ∧ alarm (Flow.Relay.move x p) G

theorem exact (h : Room M G) (f : Active x M G i) :
    detects x G M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨n,p,w,v⟩
    exact ⟨n,(stops h (invariant h f w).2).mp v⟩
  rintro ⟨n,t⟩
  obtain ⟨p,w⟩ := total h f n
  exact ⟨n,p,w,(stops h (invariant h f w).2).mpr t⟩

theorem absolute (x : Row) (p q : Point) :
    Flow.Paths.tap (Flow.Relay.move x p) q=Flow.Paths.tap x (Flow.Paths.join p q) := by
  rw [Flow.Paths.tap,Flow.Relay.move,Flow.resumed,Flow.Paths.tap]
  dsimp only [Flow.Paths.join]
  congr 1;omega

theorem readsAt (h : Room M G) (f : Active x M G i) (w : Visit x G M.d n p) :
    let j := iterateSource M.next i n
    (∀k≤j,Flow.Paths.tap x (Flow.Paths.join p (gate G k))=(k != j)) ∧
    (Flow.Paths.tap x (Flow.Paths.join p (code G j 1))=false ↔ M.done j) := by
  have y := (invariant h f w).2
  intro j
  constructor
  · intro k l
    rw [←absolute]
    exact index h y l
  rw [←absolute,instruction h y (by omega),bne_eq_false_iff_eq,eq_comm,(Charged.order M _).2]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
