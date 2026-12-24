import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteVisits

/-! The signed four-contact reader gives exactly the same report at each visit. One fixed periodically moving shape supports the fixed counter interpreter. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
open Two.Residue Flow.Silhouette
open Flow.Paths (Point tap)
open Tag.Return.Needle (stamp entry)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i : Nat} {x : Row}

def detects (f : Point → Bool) (G d : Nat) :=
  ∃n p,Visit f G d n p ∧ Frontier.ring (Frontier.away f p) G

theorem onRule (x : Row) (G d : Nat) :
    detects (tap x) G d ↔ Dual.detects x G d := by
  have e (p : Point) : Frontier.away (tap x) p=tap (Flow.Relay.move x p) :=
    funext fun q => (absolute x p q).symm
  unfold detects Dual.detects
  simp only [rule30,e]
  rfl

theorem reports (h : Dual.Room M G) (g : Live x M G i) (n : Nat) (p : Point) :
    Visit (model M G i) G M.d n p ∧ Frontier.ring (Frontier.away (model M G i) p) G ↔
    Visit (tap x) G M.d n p ∧ Frontier.ring (Frontier.away (tap x) p) G := by
  rw [sameVisits h g,rule30]
  by_cases v : Dual.Visit x G M.d n p
  · have a := (Dual.sameVisits h g).mp v
    have e : Frontier.away (tap x) p=tap (Flow.Relay.move x p) :=
      funext fun q => (absolute x p q).symm
    rw [positioned h.1 g a,sameAlarm h.1 (invariant h.1 g a).2,e]
    rfl
  simp [v]

theorem sameResult (h : Dual.Room M G) (g : Live x M G i) :
    detects (model M G i) G M.d ↔ Dual.detects x G M.d := by
  rw [←onRule]
  simp only [detects,reports h g]

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let z := instanceCode p s
    let f := model interpreterRows budget (encoded z)
    (∀n q, Visit f budget radix n q ↔ Dual.Visit (rowAt z) budget radix n q) ∧
    (detects f budget radix ↔ Two.CM.Terminates p s) := by
  intro z f
  exact ⟨sameVisits Dual.interpreterRoom (loads z),
    (sameResult Dual.interpreterRoom (loads z)).trans (Dual.correct p s)⟩

theorem motion (h : Fits M G) (i : Nat) :
    let u := stock M G
    let k := records M G
    let edge := Flow.Silhouette.right u 0 k (factor G*i)
    let T := hitTime u 0 k
    (∀p, model M G i p=true ↔
      let a : Int := ↑p.1+408-↑p.2
      a≤edge p.1 ∨ a=edge p.1+7) ∧
    (∀t, edge (t+1)=edge t ∨ edge (t+1)=edge t-1) ∧
    0<T ∧ (∀t,edge (T+t+1)-edge (T+t)=edge (t+1)-edge t) :=
  ⟨rigid _ _ _ _,Flow.Silhouette.west _ _ _ _,(one h).delay,Flow.Silhouette.periodic (one h) _⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
