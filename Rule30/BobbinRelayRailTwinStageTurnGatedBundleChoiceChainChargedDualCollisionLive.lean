import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionBound

/-!
A single fixed growing input defeats every finitely decorated translating
profile, even if it must match only the waiting pairs. Its decisions are
not eventually periodic in order of visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point tap)
variable {M : Machine} {G i n : Nat} {x : Row} {p : Point}

/-- A very weak replay demand. Only the samples during the waiting
iterations are compared. The replay may omit the entire input scan,
all instructions, the payment decision and all marker contacts. -/
def Covers (x : Row) (G d : Nat) (e : Nat → Int) (paint : Int → Bool) :=
  ∀n p, Visit x G d n p →
    let y := Flow.Relay.move x p
    ∀k j t s,opening y G k → command y G k j →
      trainAt y G d (action d j) (k%d) k t s →
      copies x e paint p G d (action d j) (k%d) k t

theorem limit (h : Room M G) (f : Live x M G i)
    {e : Nat → Int} {paint : Int → Bool} {N : Nat}
    (w : Wall e) (b : Bounded paint N) (v : Covers x G M.d e paint) (n : Nat) :
    count M (iterateSource M.next i n)≤N+1 := by
  obtain ⟨p,t,_,u,_⟩ := always h f n
  have z := v n p t _ _ (count M (iterateSource M.next i n)) (sign M (iterateSource M.next i n)) ((found h.1 u).mpr rfl) ((issued h.1 u).mpr rfl)
  rw [(order M _).1] at z
  exact lengthLimit w b h u (z ((readout h u).mpr ⟨rfl,rfl⟩))

/-- On one fixed physical row with unbounded growth, no moving
finite silhouette can cover even the waiting samples of this protocol. -/
theorem noShape (l : 4≤i) (e : Nat → Int) (paint : Int → Bool) (N : Nat)
    (w : Wall e) (b : Bounded paint N) :
    ¬ Covers (series i) 5 2 e paint := by
  intro v
  let n := 2*(N+2)
  have f : Live (series i) grain 5 i := seed ..
  have c := limit (space true) f w b v n
  change count (fork true) (valueAt i n)≤N+1 at c
  rw [(receipt true (valueAt i n)).1] at c
  have y := minimum l n
  unfold n at c y
  omega

def Switch (x : Row) (G d n : Nat) (s : Bool) :=
  ∃p,Visit x G d n p ∧
    let y := Flow.Relay.move x p
    ∃k j t,opening y G k ∧ command y G k j ∧
      trainAt y G d (action d j) (k%d) k t s

theorem selected (h : Room M G) (f : Live x M G i) (n : Nat) (s : Bool) :
    Switch x G M.d n s ↔ s=sign M (iterateSource M.next i n) := by
  constructor
  · rintro ⟨p,t,k,j,r,u,z,v⟩
    have y := (invariant h.1 f ((precisely h f).mp t)).2
    have a := (found h.1 y).mp u
    subst k
    have b := (issued h.1 y).mp z
    subst j
    rw [(order M _).1] at v
    exact ((readout h y).mp v).2
  intro e
  obtain ⟨p,t,_,y,_⟩ := always h f n
  refine ⟨p,t,_,_,count M (iterateSource M.next i n),(found h.1 y).mpr rfl,(issued h.1 y).mpr rfl,?_⟩
  rw [(order M _).1]
  exact (readout h y).mpr ⟨rfl,e⟩

theorem changing (l : 4≤i) {a b : Nat} (h : a<b) :
    ∃k u v, Switch (series i) 5 2 (a+k) u ∧
      Switch (series i) 5 2 (b+k) v ∧ u≠v := by
  obtain ⟨k,e⟩ := aperiodic l h
  have f : Live (series i) grain 5 i := seed ..
  exact ⟨k,_,_,(selected (space true) f _ _).mpr rfl,
    (selected (space true) f _ _).mpr rfl,e⟩

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
