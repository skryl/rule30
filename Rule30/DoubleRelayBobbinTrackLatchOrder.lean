import Rule30.DoubleRelayBobbinTrackLatchTiming

/-! An external reader need supply only one comparison of successive
pulse gaps. A low can never be followed by a shorter gap, even if
the observed ratio is off by a factor of two. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy
open Fifo (Word line config)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open ForwardLoom.Spur.Walker (true_bit follows)
open TrackClock (gap)
set_option Elab.async false

def unit (p : CTS.Program) (j : Nat) := (Queue.panel p).P*2^(3*j)
def extra (launch : Bool) : Nat := if launch then 0 else 21
def factor {p : CTS.Program} (x : CTS.Config p) : Nat :=
  if x.tape.headD false then 1+2^(3*x.tape.length)*Queue.body (p.rules x.phase) else 3

theorem positive (p : CTS.Program) (j : Nat) : 0<unit p j :=
  Nat.mul_pos ((Queue.panel p).e.positive _) (Nat.two_pow_pos _)

theorem scaled (p : CTS.Program) (j : Nat) : unit p (j+1)=unit p j*8 := by
  rw [unit,unit,Nat.mul_succ,Nat.pow_add,Nat.mul_assoc]

theorem base {p : CTS.Program} (x : CTS.Config p) : 1≤factor x := by
  unfold factor
  split <;> omega

private theorem formula {p : CTS.Program} {w : Word} {j : Nat}
    (l : line p w j≠[]) :
    Queue.skip (3*j) (heads p w j) + 2^(Queue.limit (3*j) (line p w j))*
      Queue.body (Queue.production p (3*j) (heads p w j)) =
      2^(3*j)*factor (config p w j) := by
  have c : (config p w j).phase=Queue.phase p (3*j) := by
    rw [Fifo.phase l]
    apply Fin.ext
    change j%p.size=3*j/3%p.size
    rw [show 3*j/3=j by omega]
  rw [factor,c,←Fifo.line,←show heads p w j=(line p w j).headD false by rfl]
  rw [Queue.production,Queue.limit,Nat.pow_add,Queue.skip]
  cases heads p w j
  · simp [Queue.body,Nat.pow_succ]
    omega
  simp only [if_true,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]

variable {P v : Word} {H : Prop}

theorem duration (h : Emitter P v H) (launch : Bool) (j : Nat) :
    gap (Clock.trace P v launch) j =
      unit (table P) j*(factor (iterateSource CTS.next (initial P v) j)+extra launch) := by
  let p := table P
  let w := Weave.input v
  have a : line p w j≠[] := h.ongoing j
  change gap (if launch then TrackClock.starts p w else TrackClock.strobes p w) j =
    unit p j*(factor (config p w j)+extra launch)
  cases launch
  · rw [if_neg (by decide),TrackClock.launchGap a,TrackClock.wait,formula a,extra,
      if_neg (by decide),unit,Nat.mul_comm 21,←Nat.mul_add,Nat.mul_assoc]
  rw [if_pos rfl,TrackClock.startsGap,true_bit _ _ _ a,(follows _ _ _ a).2,
    formula a,extra,if_pos rfl,Nat.add_zero,unit,Nat.mul_assoc]

theorem low (h : Emitter P v H) (launch : Bool) (j : Nat)
    (z : ¬High (initial P v) j) :
    2*gap (Clock.trace P v launch) j < gap (Clock.trace P v launch) (j+1) := by
  have b : factor (iterateSource CTS.next (initial P v) j)=3 := by
    unfold factor
    split
    · rename_i a
      apply False.elim
      apply z
      rw [High]
      cases t : (iterateSource CTS.next (initial P v) j).tape with
      | nil => rw [t] at a;contradiction
      | cons b w => rw [t] at a;exact congrArg some a
    rfl
  rw [duration h,duration h,b,scaled,Nat.mul_left_comm 2,Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (positive _ _)
  have := base (iterateSource CTS.next (initial P v) (j+1))
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
