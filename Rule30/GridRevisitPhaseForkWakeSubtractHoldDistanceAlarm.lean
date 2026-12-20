import Rule30.GridRevisitPhaseForkWakeSubtractHoldDistanceInput
import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochAlarm

/-!
Unbounded word comparison followed by a fresh serial program. The western
tail is alternating and the eastern exterior can be chosen arbitrarily.
The first live decision starts the program while the unspent count and
a separate payload keep travelling in the opposite direction.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance.Alarm
open LampStop.Borrow
open Script (Job)
open HiddenFollow.Pair (Bits)
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxHeartbeats 4000000

def shift (n : Nat) (v : List Job) :=
  Epoch.offset (point n) (nominal n) (Epoch.Alarm.origin (nominal n) v)
def deadline (n : Nat) (v : List Job) := Epoch.Alarm.endAt (nominal n) v
def start (n : Nat) := Dense.mark (nominal n)
def control (n : Nat) (v : List Job) := Epoch.Alarm.control (nominal n) v
def horizon (n r : Nat) := 12326+36720*r+4131*jobs n
def wall (n r : Nat) : Int := 2*↑(horizon n r)+73

variable (a b : Bits) (c : Bool) (n r : Nat) (v : List Job) (e : Row)

/-- The only bound needed for the eastern cut uses the word length
and the address. It knows neither the distance nor the payload. -/
def cropped : Row := fun i =>
  if i<wall n r then core a b c n r i else e (i-shift n v)
def board := Epoch.Alarm.row (cropped a b c n r v e) (point n) (phase n) (nominal n) v

theorem length_bound : distance a b n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [distance]; cases (a i ^^ b i) <;> simp <;> omega

theorem bounded : nominal n+34*(8*count a b n r)≤horizon n r := by
  have := length_bound a b n
  unfold nominal count horizon Half.base jobs
  omega

theorem signal : Fetch.Signal (cropped a b c n r v e) (point n) (phase n)
    (nominal n+34*(8*count a b n r)) c := by
  have f := generated a b c n r
  have w (s i : Nat) (l : s≤nominal n+34*(8*count a b n r)+lag c)
      (m : i<49) : frame (cropped a b c n r v e) s (point n+↑i)=
        frame (core a b c n r) s (point n+↑i) := by
    apply light_cone
    intro y _ u
    have z := bounded a b n r
    have k : lag c≤12 := by cases c <;> decide
    rw [cropped,if_pos (by unfold wall;unfold point Half.source at u;omega)]
  refine ⟨?_,?_,f.2.2⟩
  · intro s l
    obtain ⟨q,x,y⟩ := f.1 s l
    refine ⟨q,?_,y⟩
    intro i m
    rw [w s i (by omega) (by omega)]
    exact x i m
  intro i m
  have : (Fork.out c).width≤49 := by cases c <;> decide
  rw [w _ i (by omega) (by omega)]
  exact f.2.1 i m

theorem east (i : Int) (l : wall n r-shift n v≤i) :
    board a b c n r v e i=e i := by
  have h : point n≤i+shift n v := by
    unfold point Half.source
    unfold wall at l
    omega
  unfold shift at l h
  rw [board,Epoch.Alarm.row,Epoch.east _ _ _ h,cropped,if_neg (by omega)]
  rw [shift,Int.add_sub_cancel]

theorem west :
    Past (board a b c n r v e) (Landing.limit (deadline n v) (deadline n v)) :=
  Epoch.Alarm.fixed (signal a b c n r v e) v

theorem together :
    let y := board a b c n r v e
    let i := control n v
    let k := count a b n r
    (∀m,m≤k → run y (start n+272*m) (i+272*↑m)=decide (m<k)) ∧
    run y (start n+272*k+14) (i+272*↑k+14)=c ∧
    ∀s,detector.fires (run y s) ↔
      s=Dock.date (deadline n v) ∧ Script.value (decide (0<k)) v=true :=
  Epoch.Alarm.together (signal a b c n r v e) v

theorem edit (d : Bool) :
    let y := run (board a b c n r v e) (start n)
    let i := control n v
    let k := count a b n r
    let z := put y i d
    y i=decide (0<k) ∧
    run z (272*k+14) (i+272*↑k+14)=(c ^^ decide (0<k) ^^ d) ∧
    ∀s,detector.fires (run z s) ↔ s+start n=Dock.date (deadline n v) ∧ Script.value d v=true :=
  Epoch.Alarm.edit (signal a b c n r v e) v d

theorem mismatch (s : Nat) :
    detector.fires (run (board a b c n r [] e) s) ↔
      s=Dock.date (deadline n []) ∧ (0<r ∨ ∃i,i<n ∧ a i≠b i) := by
  rw [(together a b c n r [] e).2.2,Script.value,decide_eq_true_eq,
    ←(ready a b c n r).detect,Distance.detect]

def invert : List Job := [.op 5 false]

theorem same (s : Nat) :
    detector.fires (run (board a b c n r invert e) s) ↔
      s=Dock.date (deadline n invert) ∧ r=0 ∧ ∀i,i<n → a i=b i := by
  have f (d : Bool) : Script.value d invert=(!d) := by cases d <;> decide
  rw [(together a b c n r invert e).2.2,f,Bool.not_eq_true',decide_eq_false_iff_not,
    ←Distance.equal]
  unfold count
  omega

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance.Alarm
