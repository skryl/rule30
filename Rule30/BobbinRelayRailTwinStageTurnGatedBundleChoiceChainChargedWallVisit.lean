import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallProtocol

/-! Parameterize the four contacts by the sampled bits alone. Every return of the periodic half-line is exactly a return of the charged Rule 30 observer, in both directions. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Tag.Return.Needle
open Flow.Paths (Point tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i n : Nat} {x : Row} {p : Point}

def contact (f : Point → Bool) (G d : Nat) (p : Point) :=
  ∃ k j t m n b c y v z w,
    let r := k%d
    let a := action d j
    sense f G d k j t m n ∧
    guide G d r k c=beacon G d r b ∧
    catchup G d a r m n y=ahead G d a r m v ∧
    follower G d a r m v z=main G d r b w ∧
    p=main G d r b w

inductive Visits : (Point → Bool) → Nat → Nat → Nat → Point → Prop
  | first {f G d} : Visits f G d 0 (0,0)
  | next {f G d k p q} : contact f G d p →
      Visits (away f p) G d k q → Visits f G d (k+1) (Flow.Paths.join p q)

theorem rule30 (x : Row) (G d n : Nat) (p : Point) :
    Visits (tap x) G d n p ↔ AtPort x G d n p := by
  have eq (y : Row) (a : Point) : away (tap y) a=tap (Flow.Relay.move y a) :=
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

theorem sameContact (h : Fits M G) (f : Live x M G i) :
    contact (sample M G i) G M.d p ↔ route x G M.d p := by
  simp only [contact,route,sameScan h f]

theorem sameVisit (h : Fits M G) (f : Live x M G i) (n : Nat) (p : Point) :
    Visits (sample M G i) G M.d n p ↔ AtPort x G M.d n p := by
  induction n generalizing i x p with
  | zero => constructor <;> intro a <;> cases a <;> exact .first
  | succ n ih =>
    constructor
    · intro v
      cases v with
      | next s w =>
        have e := (sameContact h f).mp s
        rw [(landing h f).mp e,rearmed h] at w
        refine .next e ?_
        exact (ih (returned h f e).2 _).mp w
    intro v
    cases v with
    | next s w =>
      refine .next ((sameContact h f).mpr s) ?_
      have a := (ih (returned h f s).2 _).mpr w
      rw [(landing h f).mp s,rearmed h]
      exact a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
