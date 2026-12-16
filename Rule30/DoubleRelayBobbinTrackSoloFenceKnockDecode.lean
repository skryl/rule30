import Rule30.DoubleRelayBobbinTrackSoloFenceKnockShadow

/-! When the eastern neighbor is high, invert the next tap bit. It cannot stay high throughout an even half-cycle, since the tap must flip over that interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {q : Nat} {d : Int} {x : Row}

def trace (f : Film q) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, t => if neighbor f t then !(trace f n (t+1)) else change f t

theorem Cycle.blocked (h : Cycle x d q) (n t : Nat)
    (g : trace (sample x d q) (n+1) t ≠ Ruler.frame x t d) :
    trace (sample x d q) n (t+1) ≠ Ruler.frame x (t+1) d ∧
      Ruler.frame x (t+1) d=(!Ruler.frame x t d) := by
  rw [trace,h.second] at g
  cases w : Ruler.frame x t (d+1)
  · rw [w,if_neg (by decide),h.read,contact,w,Bool.or_false] at g
    exact False.elim (g rfl)
  have flip : Ruler.frame x (t+1) d=(!Ruler.frame x t d) := by
    rw [propagate,contact,w,Bool.true_or,Bool.xor_true]
  refine ⟨fun e => g ?_,flip⟩
  rw [w,if_pos rfl,e,flip,Bool.not_not]

theorem Cycle.pairs (h : Cycle x d q) (n t : Nat)
    (g : trace (sample x d q) (2*n) t ≠ Ruler.frame x t d) :
    Ruler.frame x (t+2*n) d=Ruler.frame x t d := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega] at g
    obtain ⟨a,b⟩ := h.blocked _ _ g
    obtain ⟨e,f⟩ := h.blocked _ _ a
    rw [show t+2*(n+1)=t+1+1+2*n by omega,ih _ e,f,b,Bool.not_not]

theorem Cycle.first (h : Cycle x d q) (t : Nat) :
    trace (sample x d q) q t=Ruler.frame x t d := by
  apply Classical.byContradiction
  intro no
  have e : 2*(q/2)=q := by have := h.even;omega
  have w := h.pairs (q/2) t (by rwa [e])
  rw [e,(h.phase t).1] at w
  cases z : Ruler.frame x t d <;> rw [z] at w <;> contradiction

def replay (u k : Nat) (f : Film q) : Wire.Past u k :=
  fun n => (trace f q n.val,neighbor f n.val)

theorem Cycle.both {u : Nat} (h : Cycle x (11-↑u) q) (k : Nat) :
    replay u k (sample x (11-↑u) q)=Wire.pins u k x := by
  funext n
  exact Prod.ext (h.first _) (h.second _)

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
