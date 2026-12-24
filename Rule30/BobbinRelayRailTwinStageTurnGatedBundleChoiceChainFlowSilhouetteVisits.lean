import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteRead

/-! Match the signed reader throughout the infinite execution with no change to the shape, its periodic motion or the chosen instruction table. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
open Two.Residue Flow.Silhouette
open Flow.Paths (Point tap)
open Tag.Return.Needle (stamp entry)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i n : Nat} {x : Row} {p : Point}

inductive Visit : (Point → Bool) → Nat → Nat → Nat → Point → Prop
  | first {f G d} : Visit f G d 0 (0,0)
  | next {f G d k p q} : contact f G d p →
      Visit (Frontier.away f p) G d k q →
      Visit f G d (k+1) (Flow.Paths.join p q)

theorem rule30 (x : Row) (G d n : Nat) (p : Point) :
    Visit (tap x) G d n p ↔ Dual.Visit x G d n p := by
  have eq (y : Row) (a : Point) : Frontier.away (tap y) a=tap (Flow.Relay.move y a) :=
    funext fun q => (absolute y a q).symm
  induction n generalizing x p with
  | zero => constructor <;> intro h <;> cases h <;> exact .first
  | succ n ih =>
    constructor
    · intro v
      cases v with
      | next s w =>
        rw [eq] at w
        exact .next s ((ih ..).mp w)
    intro v
    cases v with
    | next s w =>
      refine .next s ?_
      rw [eq]
      exact (ih ..).mpr w

theorem sameVisits (h : Dual.Room M G) (g : Live x M G i) (n : Nat) (p : Point) :
    Visit (model M G i) G M.d n p ↔ Dual.Visit x G M.d n p := by
  induction n generalizing i x p with
  | zero => constructor <;> intro a <;> cases a <;> exact .first
  | succ n ih =>
    constructor
    · intro v
      cases v with
      | next s w =>
        have e := (sameContact h g).mp s
        rw [(Dual.routed h g).mp e,reload h.1] at w
        have u := (Dual.equivalentRoute h g).mp e
        exact .next e ((ih (returned h.1 g u).2 _).mp w)
    intro v
    cases v with
    | next s w =>
      refine .next ((sameContact h g).mpr s) ?_
      rw [(Dual.routed h g).mp s,reload h.1]
      exact (ih (returned h.1 g ((Dual.equivalentRoute h g).mp s)).2 _).mpr w

theorem positioned (h : Fits M G) (g : Live x M G i) (u : AtPort x G M.d n p) :
    Frontier.away (model M G i) p=model M G (iterateSource M.next i n) := by
  induction n generalizing i x p with
  | zero =>
    cases u
    change Frontier.away (model M G i) (0,0)=model M G i
    funext q
    simp [Frontier.away,Flow.Paths.join]
  | succ n ih =>
    cases u with
    | next s v =>
      rw [Frontier.together,(landing h g).mp s,reload h]
      exact ih (returned h g s).2 v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
