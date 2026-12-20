import Rule30.GridRevisitPhaseForkWakeSubtractHoldDistanceAlarm

/-!
The fixed-background installation still has the raw operand pins and
each intermediate XNOR bit at the translated physical coordinates.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance.Alarm
open LampStop.Borrow.Script (Job)
open HiddenFollow.Pair (Bits)
set_option maxHeartbeats 4000000

variable (a b : Bits) (c : Bool) (n r : Nat) (v : List Job) (e : Row)

theorem shared (i : Int) (lo : point n≤i+shift n v) (hi : i+shift n v<wall n r) :
    board a b c n r v e i=Distance.load a b c n r (i+shift n v) := by
  unfold shift at lo hi
  rw [board,Epoch.Alarm.row,Epoch.east _ _ _ lo,cropped,if_pos hi,
    Distance.load,shift,Dense.east _ lo]

theorem pin (i : Nat) (h : i<jobs n) :
    board a b c n r v e (Xor.operand i-shift n v)=code a b c n i := by
  rw [shared _ _ _ _ _ _ _ _ (by unfold point Half.source Xor.operand;omega)
    (by unfold Xor.operand wall;omega),Int.sub_add_cancel,slot _ _ _ _ _ _ h]

theorem operands (i : Nat) (l : i<n) :
    let x := board a b c n r v e
    let q := fun u=>x (Xor.operand u-shift n v)
    q (11*i)=a i ∧ q (11*i+1)=b i ∧ q (11*i+9)=(!b i) ∧ q (11*i+10)=(!a i) ∧
      q (11*n)=(!c) := by
  have p (m : Nat) (h : m<jobs n) :
      board a b c n r v e (Xor.operand m-shift n v)=Distance.load a b c n r (Xor.operand m) := by
    rw [pin _ _ _ _ _ _ _ _ h,slot _ _ _ _ _ _ h]
  dsimp only
  rw [p _ (by unfold jobs;omega),p _ (by unfold jobs;omega),p _ (by unfold jobs;omega),
    p _ (by unfold jobs;omega),p _ (by unfold jobs;omega)]
  exact pins a b c n r i l

theorem cost (i : Nat) (h : i<jobs n) : time a b c n r i≤horizon n r := by
  have q (j : Nat) : Xor.charge true (code a b c n) j≤j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [Xor.charge]
      cases Xor.value true (code a b c n) j <;> simp <;> omega
  have := q i
  unfold time Xor.first Xor.elapsed horizon
  omega

theorem raw (i : Nat) (l : i<n) :
    let u := 11*i+2
    let t := time a b c n r u
    run (board a b c n r v e) t (ray u+↑t-shift n v)=(!(a i ^^ b i)) := by
  let u := 11*i+2
  let t := time a b c n r u
  have z : u<jobs n := by unfold u jobs;omega
  have h : t≤horizon n r := cost a b c n r u z
  have w : run (board a b c n r v e) t (ray u+↑t-shift n v)=
      run (fun j=>Distance.load a b c n r (j+shift n v)) t (ray u+↑t-shift n v) := by
    apply light_cone
    intro j lo hi
    apply shared
    · unfold ray at lo
      unfold point Half.source
      omega
    unfold ray at hi
    unfold wall
    omega
  rw [Stream.shift,Int.sub_add_cancel] at w
  exact w.trans (Distance.raw a b c n r i l)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance.Alarm
