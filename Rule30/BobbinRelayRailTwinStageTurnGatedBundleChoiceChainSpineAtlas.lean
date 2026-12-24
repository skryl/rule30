import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineHistory

/-! Every nonnegative advance by whole periods along the reference line is live, independently of which instruction the simulated machine executes. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

def point (G d k : Nat) := beam G (d*k)

theorem counting (h : Room M G) (f : repeatable x M G i) (k : Nat) :
    repeatable (Flow.Relay.move x (point G M.d k)) M G (i+k) := by
  obtain ⟨f,n,B,w,rfl⟩ := f
  let r := Balanced.base G (M.d*k)
  let u := bank M G
  obtain ⟨a,C,q,b⟩ := Flow.walk w u r
  have z : Flow.state u 0 r=0 := (Balanced.complete h _).1
  have e : Flow.earned u 0 r=scale G*(M.d*k) := (Balanced.complete h _).2.1
  have next : Flow.after u r=u := Balanced.repeats h k
  have x₁ : Flow.elapsed u r=30840*(G*(4*(M.d*k))) := (Balanced.span h _).1
  have x₂ : Flow.distance u r=45279*(G*(4*(M.d*k))) := (Balanced.span h _).2
  rw [z,e] at q
  rw [z,next] at b
  have paid : (scale G-1)*(M.d*k)+M.d*(i+k)=M.d*i+scale G*(M.d*k) := by
    have hG : 0<scale G := by have := Balanced.positive h; unfold scale; omega
    have := Nat.le_mul_of_pos_left (M.d*k) hG
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add]
    omega
  refine ⟨_,_,_,Flow.spending q paid,?_⟩
  change Flow.view (Double.config (Flow.ready f n B 0 u) n)
    (30840*(G*(4*(M.d*k)))+15*((scale G-1)*(M.d*k))) (45279*(G*(4*(M.d*k))))=
    Double.config (Flow.ready a (n+Flow.distance u r) (C+(scale G-1)*(M.d*k)) 0 u)
      (n+Flow.distance u r)
  rw [Flow.later,←x₁,←x₂,steps_add,b,Flow.delay q paid]

theorem all (h : Room M G) (i k : Nat) :
    Live (rowAt M G i) M G (i+k) (point G M.d k) :=
  ⟨stationary (Balanced.positive h) _,counting (i:=i) h (Balanced.loadedRow M G (M.d*i)) k⟩

theorem suffix (h : Room M G) (l : i≤j) :
    Live (rowAt M G i) M G j (point G M.d (j-i)) := by
  have t := all h i (j-i)
  rw [Nat.add_sub_of_le l] at t
  exact t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
