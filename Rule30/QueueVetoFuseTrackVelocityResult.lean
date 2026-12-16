import Rule30.QueueVetoFuseTrackVelocityWalk

/-! A genuine moving clock has a fixed ray and a changed tap.
That pair excludes every late fast prefix, even without a fixed
rank, prescribed phase, visible packet or bounded waiting time. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable {q a b p : Int} {t : Nat}

def limit (c : Clock) := c.d+2*↑c.P+143
def startup (c : Clock) (a : Int) := (3*(limit c-a)+3455).toNat/23

/-- A changed tap and an unchanged site congruent to it cannot
both remain in the Flare medium for the next header period. -/
theorem cap (c : Clock) (h : Base (run c.x t) b p) :
    b≤limit c+↑t := by
  apply Int.le_of_not_gt
  intro v
  unfold limit at v
  let i := c.d+(c.tap 0-c.d)%143
  have u : c.d≤i := by unfold i;omega
  have w : c.tap 0≤c.d := by unfold Clock.tap;omega
  have g := c.change 0
  rw [Clock.row,Nat.pow_zero,Nat.mul_one] at g
  apply (Ruler.front g t).1
  have e := Ruler.same c.H t i u
  rw [←Ruler.add,Nat.add_comm,frame,frame,run_add,
    h.below _ _ (by unfold i;omega),h _ (by unfold i;omega)] at e
  rw [←Ruler.add,Nat.add_comm,frame,frame,run_add,
    h.below _ _ (by omega),h _ (by omega)]
  exact (same (by unfold i;omega)).trans (e.trans (same (by unfold i;omega)))

theorem stable (c : Clock) (h : History.Spot c.x q a) (l : startup c a<t)
    (i : Nat) (e : i<size) (v : Fits (run c.x t) b (node i)) :
    4096≤(node i).cost := by
  have m := cap c v.1
  unfold startup at l
  apply Nat.le_of_not_gt
  intro u
  have z := fast h e v (by omega)
  omega

/-- After a finite startup the western medium can never regain
more than 164 sites from any then-current first disagreement. -/
theorem future (c : Clock) (h : History.Spot c.x q a) (l : startup c a<t)
    (ht : History.Spot (run c.x t) (q+39*↑t) b) (u : Nat) :
    ∃ d,History.Spot (run c.x (t+u)) (q+39*↑(t+u:Nat)) d ∧ d≤b+164 := by
  obtain ⟨d,g,_⟩ := ht.walk u
  obtain ⟨i,v,k⟩ := obtainFit g
  rw [run_add,show q+39*↑(t+u:Nat)=q+39*↑t+39*↑u by omega]
  exact ⟨d,g,slow ht v k (stable c h l)⟩

/-- A time-independent eastern ceiling for every intact half,
without any phase or cadence requirement. -/
theorem ceiling (c : Clock) (h : History.Spot c.x q a) (g : Base (run c.x t) b p) :
    b≤limit c+↑(startup c a)+165 := by
  by_cases u : t≤startup c a
  · have z := cap c g
    omega
  obtain ⟨r,k,_⟩ := h.walk (startup c a+1)
  have m := cap c k.1
  obtain ⟨d,f,e⟩ := future c h (by omega) k (t-(startup c a+1))
  rw [Nat.add_sub_of_le (by omega : startup c a+1≤t)] at f
  have z := Phase.agree f.1 g
  have y : b≤d := by
    apply Int.le_of_not_gt
    intro w
    exact f.2 ((g d w).trans (same (by omega)))
  omega

/-- A fixed gap to any moving ray can hold only up to an explicit
finite tick. A larger gap must pay the remaining distance in full. -/
theorem gap (c : Clock) (h : History.Spot c.x q a) (r s : Int)
    (g : Base (run c.x t) (r+↑t-s) p) :
    ↑t≤limit c+↑(startup c a)+165-r+s := by
  have z := ceiling c h g
  omega

end Rule30.QueueVeto.FuseTrack.Velocity
