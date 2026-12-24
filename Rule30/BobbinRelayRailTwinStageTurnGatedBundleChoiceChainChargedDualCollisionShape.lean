import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionLoop

/-!
A single moving profile with any fixed finite decorations cannot issue
arbitrarily long waiting trains. Its motion can depend arbitrarily on
the input and time, subject only to an eastward speed limit.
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

open Flow.Paths (Point)

variable {e : Nat → Int} {paint : Int → Bool} {N : Nat}

/-- Any finitely decorated silhouette with constant ends. It may have
several edges or repeated bands and the two tail values may agree. -/
def Bounded (paint : Int → Bool) (N : Nat) :=
  (∀x y : Int,x≤-↑N → y≤-↑N → paint x=paint y) ∧
  (∀x y : Int,↑N≤x → ↑N≤y → paint x=paint y)

def abscissa (e : Nat → Int) (p : Point) :=
  (↑p.1 : Int)+408-↑p.2-e p.1

def shade (e : Nat → Int) (paint : Int → Bool) (p : Point) :=
  paint (abscissa e p)

theorem forward (w : Wall e) {p q : Point} (u : p.2=q.2) (h : p.1≤q.1) :
    abscissa e p ≤ abscissa e q := by
  have := w p.1 q.1 h
  unfold abscissa
  omega

theorem jump (w : Wall e) {p q : Point} (u : p.2=q.2) (h : p.1≤q.1)
    (d : shade e paint p≠shade e paint q) :
    abscissa e p < abscissa e q := by
  have := forward w u h
  have n : abscissa e p≠abscissa e q := fun t => d (congrArg paint t)
  omega

theorem spanBound (b : Bounded paint N) {p q : Point}
    (a : abscissa e p<abscissa e q) (d : shade e paint p≠shade e paint q) :
    -↑N<abscissa e q ∧ abscissa e p<↑N := by
  constructor
  · apply Int.lt_of_not_ge
    intro h
    exact d (b.1 _ _ (by omega) h)
  apply Int.lt_of_not_ge
  intro h
  exact d (b.2 _ _ h (by omega))

/-- Every waiting cycle is 10 on a single light ray. Hence each visit
must consume more of a fixed silhouette in the eastward direction.
No assumption on its motion to the west is needed. -/
theorem limited (w : Wall e) (b : Bounded paint N) (f g : Nat → Point)
    (d : ∀k,(f k).2=(g k).2 ∧ (f k).1≤(g k).1)
    (l : ∀k,(g k).2=(f (k+1)).2 ∧ (g k).1≤(f (k+1)).1)
    {n : Nat} (a : ∀k<n,shade e paint (f k)=true ∧ shade e paint (g k)=false) :
    n≤N+1 := by
  have y (k : Nat) (u : k<n) :
      -↑N<abscissa e (g k) ∧ abscissa e (f k)<↑N ∧
      abscissa e (f k)<abscissa e (g k) := by
    have v : shade e paint (f k)≠shade e paint (g k) := by rw [(a k u).1,(a k u).2];decide
    have j := jump w (d k).1 (d k).2 v
    obtain ⟨c,t⟩ := spanBound b j v
    exact ⟨c,t,j⟩
  have comb (k : Nat) (u : k+1<n) : abscissa e (g k)<abscissa e (f (k+1)) := by
    apply jump w (l k).1 (l k).2 (paint:=paint)
    rw [(a k (by omega)).2,(a _ u).1];decide
  have climb (k : Nat) (u : k<n) : -↑N+2*↑k<abscissa e (g k) := by
    induction k with
    | zero => simpa using (y 0 u).1
    | succ k ih =>
      have h := ih (by omega)
      have j := comb k u
      have t := (y _ u).2.2
      omega
  by_cases h : N+1<n
  · have r := climb N (by omega)
    have t := comb N h
    have v := (y _ h).2.1
    omega
  omega

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
