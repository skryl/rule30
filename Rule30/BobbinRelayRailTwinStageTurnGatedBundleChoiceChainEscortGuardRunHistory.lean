import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunBack

/-!
Every real return is unique and restores the full interpreted state on the same orbit. A terminal guard never takes the return path.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d i k : Nat} {x : Row} {p q : Point}

theorem raw (x : Row) (p q : Point) :
    guard (Flow.Relay.move x p) q=guard x (Flow.Paths.join p q) := by
  rw [guard,guard,Balanced.absolute,Balanced.absolute,Balanced.associating]

inductive Visit (x : Row) (d : Nat) : Nat → Point → Prop
  | first : Visit x d 0 (0,0)
  | next {k p q r} : Visit x d k p → Out (Flow.Relay.move x p) d q →
      guard x (Flow.Paths.join p q)=(true,false) → Back d q r →
      Visit x d (k+1) (Flow.Paths.join p r)

theorem elapsed (g : Fast M) (l : ¬M.done i) : 0<(arrive M i).1 := by
  have v : 0<Trigger.width M.d := by have := Trigger.wide M.d;omega
  have u := (Spine.rising g.1 l).1
  have s := Nat.mul_pos (Nat.mul_pos (by decide : 0<123360) v)
    (Nat.mul_pos (amount M.d).1 (show 0<M.next i-i by omega))
  rw [arrive,arrival (atWall g l).1 M.pos (limit M.pos) (Trigger.wide _),
    Spine.beam,Spine.formula]
  dsimp only
  omega

theorem history (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) (w : Visit x M.d k p) :
    let j := iterateSource M.next i k
    Live (Flow.Relay.move x p) M j ∧ ¬M.done j ∧
      Spine.On (Trigger.width M.d) p ∧ k≤p.1 := by
  induction w with
  | first =>
    rw [Flow.Relay.move,Flow.startView]
    exact ⟨f,l,Spine.zero _,Nat.le_refl _⟩
  | next _ y a z ih =>
    obtain ⟨s,b,c,t⟩ := ih
    obtain rfl := (turns h g s b).mp y
    have e := z.2
    obtain rfl := (returning g b).mp z
    rw [←raw] at a
    rw [←Flow.Relay.joined,Spine.extend]
    refine ⟨again h g s b,(decision h g s b).2.mp a,(Spine.shift c _).mpr e,?_⟩
    have u := elapsed g b
    dsimp only [Flow.Paths.join]
    omega

theorem unique (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) (w : Visit x M.d k p) (v : Visit x M.d k q) : p=q := by
  induction w generalizing q with
  | first => cases v;rfl
  | next y b _ t ih =>
    cases v with
    | next v₁ b₁ _ t₁ =>
      obtain rfl := ih v₁
      obtain ⟨s,j,_⟩ := history h g f l y
      obtain rfl := (turns h g s j).mp b
      obtain rfl := (turns h g s j).mp b₁
      rw [(returning g j).mp t,(returning g j).mp t₁]

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
