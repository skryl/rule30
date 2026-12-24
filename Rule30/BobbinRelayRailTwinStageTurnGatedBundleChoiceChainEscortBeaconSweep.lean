import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconScan

/-!
No direction is carried along the return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table)
variable {M : Machine} {i j k m : Nat} {x : Row} {p q : Point}
variable {E : Point → Bool} {u : Table m}

theorem programmed (s : Supported M) (f : Dwell.ready x M i) (u : ¬M.done j) :
    poll x M.d (Dwell.strike M.d i j) q ↔ q=stage M i j (Dwell.key M j) := by
  obtain ⟨w,y,_⟩ := Dwell.waitBounds s u
  have z (t r : Nat) (v : 0<r) (e : r+t=Dwell.delay M j) :
      Poll x M.d (Dwell.atSlot M.d i j r) q ↔ q=stage M i j (Dwell.key M j) := by
    induction t generalizing r with
    | zero =>
      rw [Nat.add_zero] at e
      subst r
      constructor
      · intro h
        cases h with
        | take a => exact ((spotted s f w y u).mp a).2
        | pass n _ => exact False.elim (n _ ((spotted s f w y u).mpr ⟨rfl,rfl⟩))
      exact fun a => .take ((spotted s f w y u).mpr ⟨rfl,a⟩)
    | succ t ih =>
      have b (p) : ¬mark x (Dwell.atSlot M.d i j r) p := by
        intro a
        have := ((spotted s f v (by omega) u).mp a).1
        omega
      have r₁ := ih (r+1) (by omega) (by omega)
      rw [Dwell.advance] at r₁
      constructor
      · intro h
        cases h with
        | take a => exact False.elim (b _ a)
        | pass _ h => exact r₁.mp h
      exact fun h => .pass b (r₁.mpr h)
  rw [poll,Dwell.beginAt]
  exact z (Dwell.delay M j-1) 1 (by decide) (by omega)

theorem afterMark (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m j) (g : 0<j) (l : i≤j) (b : ¬(machine u).done j)
    (t : k≤18) :
    Seek x E (Flow.Paths.join (stage (machine u) i j k) Dwell.retreat) p ↔
      p=Dwell.origin (machine u).d i j (Dwell.delay (machine u) j) := by
  obtain ⟨q,y,_⟩ := position v l b
  have e := (Dwell.long (machine u).pos g (Dwell.delay (machine u) j)).1
  have h : k+1≤Dwell.distance (machine u).d j (Dwell.delay (machine u) j) := by omega
  have w := walk (x:=x) (q:=p) E (fun r => stage (machine u) i j (k+1+r))
    (Dwell.distance (machine u).d j (Dwell.delay (machine u) j)-(k+1))
    (fun r => Dwell.more ..)
    (fun _ r => earlier (supports u) a f l y (by omega))
    (by dsimp only;rw [Nat.add_sub_of_le h]; exact arrived a f v l b)
  dsimp only at w
  simp only [Nat.add_sub_of_le h,Nat.add_zero,stage,Dwell.arrival (machine u).pos l] at w
  rw [stage,←Dwell.more]
  exact w

/-- The launch needs no copy of the position inside the winning group. -/
def sweep (x : Row) (d : Nat) (E : Point → Bool) (p q : Point) :=
  ∃g,poll x d p g ∧ Seek x E (Flow.Paths.join g Dwell.retreat) q

theorem common (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m j) (g : 0<j) (l : i≤j) (b : ¬(machine u).done j) :
    sweep x (machine u).d E (Dwell.strike (machine u).d i j) q ↔
      q=Dwell.origin (machine u).d i j (Dwell.delay (machine u) j) := by
  simp only [sweep,programmed (supports u) f b,exists_eq_left]
  exact afterMark a f v g l b (Dwell.bounds ((supports u).2.2 _ b).1).2

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
