import Rule30.QueueDialBearingSelect

/-! Every report ray reaches the positive half-line at the required angle. Its world position always trails the light front. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (n r : Nat)

theorem after : r<date p w n r := by
  have u := Nat.le_mul_of_pos_left (pick p w n r) (Nat.two_pow_pos (step p w n))
  have z := limits p w n r
  unfold date stamp hour
  omega

theorem close : point p w n r<↑(date p w n r) := by
  have z : ray p w n<0 := low p w _
  change ray p w n+↑(date p w n r)<_
  omega

theorem unreachable : ¬(32*↑(date p w n r)+22≤point p w n r) := by
  have := close p w n r;omega

theorem speed (h : 200≤r) : (↑(date p w n r):Int)<2*point p w n r := by
  let u := (clock p w).P*2^(3*n+1)
  have d : 0<u := Nat.mul_pos (clock p w).positive (Nat.two_pow_pos _)
  have v : 2^step p w n=u*4 := by
    rw [step,Nat.pow_add,←power,show 3*n+3=3*n+1+2 by omega,
      Nat.pow_add _ _ 2,←Nat.mul_assoc]
    rfl
  have y : 200≤pick p w n r := Nat.le_trans h (limits p w n r).1
  have l : 800*u≤date p w n r := by
    have c := Nat.mul_le_mul_left (u*4) y
    rw [date,stamp,v];omega
  have f : Flare.inspect (-31) u≤ray p w n := band p w _
  have a : 0≤Flare.probe ((40*↑u)%143) := by
    unfold Flare.probe
    repeat' first | split | omega
  unfold Flare.inspect at f
  change _<2*(ray p w n+↑(date p w n r))
  omega

theorem repeats (k : Nat) :
    let b := pick p w n r+143*k
    angle (site p w n b) (stamp p w n b)=92 := by
  intro b
  rw [site,aligned]
  have z := instant p w n r
  have e : stamp p w n b=date p w n r+143*(2^step p w n*k) := by
    rw [stamp,date,stamp,show b=pick p w n r+143*k from rfl,
      Nat.mul_add,Nat.mul_left_comm (2^step p w n) 143,Nat.add_assoc]
  rw [e];omega

theorem unique {a b : Nat}
    (x : angle (site p w n a) (stamp p w n a)=92)
    (y : angle (site p w n b) (stamp p w n b)=92) : a%143=b%143 := by
  rw [site,aligned,stamp] at x y
  have f : (↑(2^step p w n*a:Nat):Int)%143=↑(2^step p w n*b:Nat)%143 := by omega
  clear x y
  generalize step p w n=j at f
  induction j with
  | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul] at f;omega
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_right_comm _ 2 b] at f
    apply ih;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
