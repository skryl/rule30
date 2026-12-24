import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemLoop

/-!
Every visit is a pair of views of one initial row at a common tick.
The probe separation has an exact formula and grows without bound on infinite runs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {G i n : Nat} {x : Row} {b : Bool} {p q : Point}

def gap (G d : Nat) (b : Bool) (i : Nat) :=
  181116*G*(if b then 0 else d*coarse G i)

theorem separation (g : Growing M) (l : ¬M.done i) (G : Nat) (b : Bool) :
    gap G M.d b i+(home M G i).2=(mirror M G i b).2+gap G M.d false (M.next i) := by
  have t := (charge M.pos (compiled g l) G).1
  dsimp only [gap,home,mirror,main,side,point]
  rw [t,←Nat.mul_add,←Nat.mul_add]
  cases b <;> simp only [drift,Bool.false_eq_true,if_false,if_true,Nat.mul_add] <;> omega

inductive Visit (x : Row) (G d : Nat) : Nat → Point → Point → Bool → Prop
  | first : Visit x G d 0 (0,0) (0,0) true
  | next {k p q b u v} : Visit x G d k p q b →
      route (Flow.Relay.move x p) (Flow.Relay.move x q) G d b u v →
      Visit x G d (k+1) (Flow.Paths.join p u) (Flow.Paths.join q v) false

theorem history (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d n p q b) :
    let j := iterateSource M.next i n
    let x := Spine.rowAt M G i
    Live (Flow.Relay.move x p) (Flow.Relay.move x q) M G j b ∧
    p.1=q.1 ∧ n≤p.1 ∧ q.2+gap G M.d b j=p.2 ∧ i+n≤j := by
  induction r with
  | first =>
    dsimp only [Flow.Relay.move,iterateSource]
    rw [Flow.startView]
    exact ⟨initial M G i,rfl,Nat.le_refl _,by simp [gap],Nat.le_refl _⟩
  | @next k p q b u w _ t ih =>
    obtain ⟨f,e,m,d,z⟩ := ih
    obtain ⟨a,y,a₁⟩ := returns h g v f t
    obtain ⟨l,e₁,e₂⟩ := (result h g v f).mp t
    have l₁ := (Spine.rising g l).1
    have s := separation g l G b
    rw [←e₁,←e₂] at s
    dsimp only
    rw [Spine.extend,←Flow.Relay.joined,←Flow.Relay.joined]
    refine ⟨a₁,?_,?_,?_,?_⟩ <;> dsimp only [Flow.Paths.join] <;> omega

theorem continuation (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d n p q b)
    (l : ¬M.done (iterateSource M.next i n)) :
    let x := Spine.rowAt M G i
    ∃u w,route (Flow.Relay.move x p) (Flow.Relay.move x q) G M.d b u w ∧
      Visit x G M.d (n+1) (Flow.Paths.join p u) (Flow.Paths.join q w) false := by
  have f := (history h g v r).1
  have e := (result (p:=home M G (iterateSource M.next i n))
    (q:=mirror M G (iterateSource M.next i n) b) h g v f).mpr ⟨l,rfl,rfl⟩
  exact ⟨_,_,e,.next r e⟩

theorem unbounded (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d n p q false) :
    q.2+181116*G*(M.d*coarse G (i+n))≤p.2 := by
  obtain ⟨_,_,_,s,t⟩ := history h g v r
  rw [←s]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Tag.Return.Needle.grow (positive v).2.2 t))) _

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
