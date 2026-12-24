import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldExact

/-! Long translated copies of the actual Rule 30 stock. One and the same
translation works for all covered frames, all pin visits and all guard reads. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {M : Machine} {x y : Row} {i j r b n : Nat}

def distance (d n : Nat) := period d*n
def shiftBy (d n : Nat) : Point := beat 3 (distance d n) 0
def enoughStock (d i n : Nat) := load d*i≤14*distance d n

theorem arbitrarilyLate (M : Machine) (i t : Nat) :
    ∃ n, enoughStock M.d i n ∧ t < (shiftBy M.d n).1 := by
  let n := load M.d*i+t+1
  have w : n≤distance M.d n := Nat.le_mul_of_pos_left _ (size M.pos).2.2.2.1
  refine ⟨n,?_,?_⟩
  · unfold enoughStock
    unfold n at *
    omega
  · rw [shiftBy,Spine.formula]
    dsimp only
    unfold n at *
    omega

theorem collapse (M : Machine) (e : i%M.d=0) (r : Nat) :
    Flow.after (tape M) (pitch M.d*i+r)=Flow.after (tape M) r := by
  funext k
  rw [Flow.after,Flow.after,show k+(pitch M.d*i+r)=pitch M.d*i+(k+r) by omega,phase M e]

theorem stockCopy (f : Port x M i) (g : Port y M j) (e : i%M.d=0) (u : j%M.d=0)
    (w : enoughStock M.d i n) (a : b≤14*r+load M.d*i) (z : Nat) :
    Flow.Relay.move x (beat 3 r b) (407-↑z)=
    Flow.Relay.move y (Flow.Paths.join (beat 3 r b) (shiftBy M.d n)) (407-↑z) := by
  unfold enoughStock at w
  have c : b+0≤14*(r+distance M.d n)+load M.d*j := by omega
  rw [shiftBy,Balanced.sum,Trigger.literal (active f r a),
    Trigger.literal (active g _ c),collapse _ e,collapse _ u,distance,shiftTape]

/-- Moving K frames back at the same date extends the comparison east. -/
theorem radius (x : Row) {k : Nat} (h : k≤r) (b z : Nat) :
    Flow.Relay.move x (beat 3 r b) (407+↑(543348*k : Nat)-↑z)=
    Flow.Relay.move x (beat 3 (r-k) (b+24672*k)) (407-↑z) := by
  rw [Spine.formula,Spine.formula,Flow.Relay.move,Flow.Relay.move]
  dsimp only [Flow.view]
  congr 1 <;> omega

theorem wideCopy (f : Port x M i) (g : Port y M j) (e : i%M.d=0) (u : j%M.d=0)
    (w : enoughStock M.d i n) {k : Nat} (h : k≤r)
    (a : b+24686*k≤14*r+load M.d*i) (z : Nat) :
    Flow.Relay.move x (beat 3 r b) (407+↑(543348*k : Nat)-↑z)=
    Flow.Relay.move y (Flow.Paths.join (beat 3 r b) (shiftBy M.d n))
      (407+↑(543348*k : Nat)-↑z) := by
  rw [radius x h,stockCopy f g e u w (by omega),shiftBy,Balanced.sum,Balanced.sum,
    radius y (show k≤r+distance M.d n by omega)]
  rw [show r-k+distance M.d n=r+distance M.d n-k by omega,Nat.add_zero,Nat.add_zero]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
