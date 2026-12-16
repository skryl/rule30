import Rule30.QueueVetoFuseTrackVelocityStep
import Rule30.QueueVetoFuseTrackVelocityLinks

/-! At most twenty contacts on a fixed moving ray, over the entire
ordinary orbit. A contact requires a first physical disagreement at
that exact position. A bare background bit is insufficient. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity.Hits
open Center.Masks (repeatBlock repeat_bit)
set_option maxRecDepth 8192
set_option Elab.async false

def touch (x : Row) (r : Int) := ∃ p,History.Edge x r p

open Classical in
noncomputable def count (x : Row) (r : Int) : Nat → Nat
  | 0 => if touch x r then 1 else 0
  | t+1 => if touch (run x (t+1)) (r+↑(t+1:Nat))
           then count x r t+1 else count x r t

def offset (y : Meter) (r b : Int) :=
  if y.slow then r-b else b-r

variable {x : Row} {r b : Int} {i t : Nat}

theorem touching (h : Fits x b (node i)) (l : i<size) :
    touch x r ↔ offset (meter i) r b=0 := by
  constructor
  · rintro ⟨p,u⟩
    have e := h.exactSite (closed l).1 (asSpot u)
    unfold offset
    split <;> omega
  intro e
  have y : r=b := by unfold offset at e;split at e <;> omega
  exact ⟨_,by rw [y];exact h.edge (closed l).1⟩

theorem drift {x y : Meter} (D : Nat) (h : x.slow=y.slow) (r b : Int) (t : Nat) :
    offset x (r+↑t) (b+1-↑D)+↑(inc x D)=
      offset y (r+↑(t+1:Nat)) b+↑(dec x D) := by
  unfold offset inc dec
  rw [h]
  split <;> omega

theorem recorded (r : Int) (l : i<size) (h : Fits (run x t) b (node i)) :
    Permit (meter i) (count x r t) (offset (meter i) (r+↑t) b) := by
  induction t generalizing i b with
  | zero =>
    rw [run] at h
    have p := start (allLinks l).1 (Nat.zero_le _) (offset (meter i) r b)
    rw [Int.natCast_zero,Int.add_zero,count]
    by_cases e : touch x r
    · rw [if_pos e]
      rwa [addHit,if_pos ((touching h l).mp e)] at p
    rw [if_neg e]
    rwa [addHit,if_neg (mt (touching h l).mpr e)] at p
  | succ t ih =>
    let k := pair (run x t) (b+↑(node i).n)
    have w : k<4 := short ..
    obtain ⟨v,g⟩ := (closed l).2.2 k w
    have u := (allLinks l).2 k w
    have p := h
    rw [run] at p
    have m := ih v (p.previous g)
    have f := enter u (allLinks v).1 (allLinks l).1 m (fun z => drift _ z r b t)
    rw [count]
    by_cases e : touch (run x (t+1)) (r+↑(t+1:Nat))
    · rw [if_pos e]
      rwa [addHit,if_pos ((touching h l).mp e)] at f
    rw [if_neg e]
    rwa [addHit,if_neg (mt (touching h l).mpr e)] at f

/-- Counts all ticks from zero through T, including both endpoints.
There are no conditions at infinity on either side. -/
theorem twenty (x : Row) (r : Int) (T : Nat) : count x r T≤20 := by
  induction T with
  | zero => rw [count];split <;> decide
  | succ t ih =>
    by_cases e : touch (run x (t+1)) (r+↑(t+1:Nat))
    · obtain ⟨p,h⟩ := e
      obtain ⟨i,v,g⟩ := obtainFit (asSpot h)
      exact (recorded r v g).bound
    rwa [count,if_neg e]

end Rule30.QueueVeto.FuseTrack.Velocity.Hits
