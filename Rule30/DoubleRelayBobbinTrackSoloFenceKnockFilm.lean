import Rule30.DoubleRelayBobbinTrackSoloFenceKnockDecode

/-! The one-ray input can be collected on any provisional continuation at all. It determines every control site of the finished row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

open Post.Resume (group increase)
open Post.Reader (interval)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Pair (tune fire steps)
variable {x y : Row} {q u : Nat} {d : Int}

theorem Cycle.transport (h : Cycle x d q) (e : ∀i≥d,x i=y i) : Cycle y d q := by
  refine ⟨h.pos,h.even,?_,?_⟩
  · rw [←Ruler.same e _ _ (Int.le_refl _),←e _ (Int.le_refl _)]
    exact h.hit.1
  intro i l
  rw [←Ruler.same e _ _ (by omega),←e _ (by omega)]
  exact h.hit.2 _ l

theorem Cycle.provisional (h : Cycle x (11-↑u) q) (k : Nat)
    (e : ∀i≥11-(u:Int),x i=y i) :
    replay u k (sample y (11-↑u) q)=Wire.pins u k x := by
  rw [(h.transport e).both]
  funext n
  exact Prod.ext (Ruler.same e _ _ (Int.le_refl _)).symm
    (Ruler.same e _ _ (by omega)).symm

variable {s : Job} (p : Stage s)

def duration := 2*group (tune p).clock p.rank

theorem scheduled :
    Cycle (tune p).pilot (11-↑p.depth) (duration p) := by
  have q : duration p=(tune p).clock.P*2^(3*p.rank+1) := by
    rw [duration,group,Nat.pow_succ]
    ac_rfl
  refine ⟨by unfold duration;have := Post.Resume.size (tune p).clock p.rank;omega,
    by unfold duration;omega,?_⟩
  rw [q,p.margin.2,←Pair.tap p]
  exact (tune p).clock.change _

theorem ratio :
    35*(p.depth+28)*(2*duration p)≤fire p ∧
    28*(p.depth+28)*(2*duration p+1)≤fire p := by
  let c := (tune p).clock
  have h : _≤fire p := (interval c s.live p.rank).1
  have d : (11:Int)-↑p.depth=c.tap (3*p.rank+1) :=
    p.margin.2.trans (Pair.tap p).symm
  rw [Clock.tap,show c.d=38 from rfl] at d
  have a : Post.Resume.gap c p.rank=p.depth+27 := by unfold Post.Resume.gap;omega
  have z := Post.Resume.size c p.rank
  have w := Nat.le_mul_of_pos_right (p.depth+28) z
  rw [increase,a,Nat.mul_add] at h
  rw [Nat.add_mul] at w
  change 35*(p.depth+28)*(2*(2*group c p.rank))≤_ ∧
    28*(p.depth+28)*(2*(2*group c p.rank)+1)≤_
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm p.depth,
    Nat.mul_comm p.depth (group c p.rank),Nat.mul_comm (group c p.rank) 27] at h w ⊢
  omega

def circuit (u k : Nat) (f : Film q) := compiler u k (replay u k f)

variable (s : Job) (n : Nat)

theorem supplied (y : Row)
    (e : ∀i≥(11:Int)-↑(stage s n).depth,(tune (stage s n)).pilot i=y i)
    (d : Nat) (l : (stage s n).depth<d) (r : d≤visit s n) :
    let u := (stage s n).depth
    let f := sample y (11-↑u) (duration (stage s n))
    row s (11-↑d)=circuit u (hops s n) f (11-↑d) := by
  let p := stage s n
  have a : ∀i≥(11:Int)-↑p.depth,(tune p).pilot i=row s i := by
    rw [p.margin.2]
    exact (window s n).priority
  have w : Cycle (row s) (11-↑p.depth) (duration p) := (scheduled p).transport a
  dsimp only
  rw [circuit,w.provisional _ (fun i b=>(a i b).symm.trans (e i b))]
  exact hardware s n d l r

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
