import Rule30.PentaTollEastStrikeGridFifoCadenceProbe

/-! All proposed deliveries go to armed slots in chronological order.
Each pickup is strictly inside the sampled bit's future cone. This is
a statement about geometry, without any transport assumption. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Probe
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
open ForwardLoom.Spur
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 850

variable {P w : Word} (a : Board P w) {i j : Nat}

def opening (k : Nat) := a.device.P*date a k
def span (k : Nat) := a.device.P*2^(rank 8 k)

theorem large (k : Nat) : 2147483648≤span a k :=
  Nat.le_trans (TrackChime.Cycle.large P w) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem bounded (k : Nat) :
    opening a k+4*span a k<tick a 8 k ∧ tick a 8 k≤opening a k+6*span a k := by
  have e := clearance a.device (rank 8 k) (date a k)
  unfold opening span tick
  rw [Nat.mul_left_comm 4,Nat.mul_left_comm 6,←Nat.mul_add,←Nat.mul_add]
  exact ⟨Nat.mul_lt_mul_of_pos_left e.1 a.device.positive,Nat.mul_le_mul_left _ e.2⟩

theorem visible (k : Nat) :
    (opening a k:Int)+2*span a k<pin a 8 k ∧ pin a 8 k≤(tick a 8 k:Int)+↑a.d := by
  have l : 2*a.R≤span a k :=
    Nat.le_trans a.short (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have h : -(span a k:Int)-2*↑a.R≤a.device.tap (rank 8 k) := a.lower _
  have := bounded a k
  have := a.upper (rank 8 k)
  unfold pin
  omega

theorem increasing (h : i≤j) : opening a i≤opening a j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    refine Nat.le_trans (ih (by omega)) (Nat.mul_le_mul_left _ ?_)
    rw [date,date,Board.schedule,Walker.advance]
    dsimp only
    omega

theorem later (h : i<j) :
    tick a 8 i+3670016<tick a 8 j ∧ pin a 8 i<pin a 8 j := by
  have s : 8*span a i≤span a j := by
    unfold span
    rw [Nat.mul_left_comm 8,show 8=2^3 from rfl,←Nat.pow_add]
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide) (by unfold rank;omega)
  have l : a.d≤span a i := Nat.le_trans a.width
    (Nat.le_trans (Nat.le_trans (by omega : a.R≤2*a.R) a.short)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  have := large a i
  have := increasing a (Nat.le_of_lt h)
  have := bounded a i
  have := bounded a j
  have := visible a i
  have := visible a j
  omega

/-- Use the next multiple of seven slots as a time unit. Two such
blocks per unit, then five more slots, give a qualified odd slot. -/
def slot (k : Nat) := 14*(tick a 8 k/3670016+1)+5
def arrival (k : Nat) := 524288*slot a k+69108

theorem armed (k : Nat) : slot a k%14=5 := by unfold slot;omega

theorem ordered (h : i<j) : slot a i<slot a j := by
  have := (later a h).1
  unfold slot
  omega

theorem transit (k : Nat) :
    2*tick a 8 k+2690548<arrival a k ∧ arrival a k≤2*tick a 8 k+10030580 := by
  unfold arrival slot
  omega

theorem cone (P w : Word) (k : Nat) :
    let b := board P w
    let dt := (arrival b k:Int)-tick b 8 k
    0<dt ∧ pin b 8 k-dt<168 ∧ 168<pin b 8 k+dt := by
  have g := transit (board P w) k
  have f := visible (board P w) k
  rw [show (board P w).d=8 by rfl] at f
  dsimp only
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Probe
