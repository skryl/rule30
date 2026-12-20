import Rule30.TrackSpoolSpindleAxleDialMeterFoldWheelCause

/-!
A common first marker. The complete normalized word is idle before
the true count and active at the true count for either Boolean result.
Thus a single local bit sampled on a fixed schedule suffices.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Packet (Has evolve agree)
open Ruler (frame)
set_option maxHeartbeats 1250000
set_option maxRecDepth 6600

variable {x : Row} {j : Int} {v : Bool} {k n : Nat}

theorem At.epochs (h : At x j n v) (l : k≤n) :
    At (frame x (96*k)) j (n-k) v := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,Nat.sub_zero];exact h
  | succ k ih =>
    have g := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at g
    rw [Nat.mul_succ,Ruler.add]
    exact g.next

theorem At.before (h : At x j n v) (l : k<n) :
    Has (frame x (poll k)) (j-144) 16 idle := by
  have z := h.epochs (k:=k+1) l
  have a := z.bank (k:=0) (by omega)
  rw [Nat.mul_zero,Ruler.origin] at a
  have d := Dial.advance (b:=16) a 6 (by decide)
  rw [←Ruler.add,show 96*(k+1)+6=poll k by unfold poll;omega] at d
  exact d.replace (Nat.le_refl _) (show agree 16 (evolve (stock 0) 6) idle=true by decide +kernel)

theorem At.pin (h : At x j n v) (l : k≤n) :
    frame x (poll k) (j-129)=decide (k=n) := by
  rw [show j-129=j-144+↑(15:Nat) by omega]
  by_cases a : k=n
  · subst k
    rw [←h.output 15 (by decide),decide_eq_true rfl]
    cases v <;> rfl
  rw [←h.before (k:=k) (by omega) 15 (by decide),decide_eq_false a]
  rfl

theorem Wheel.Runs.first {T : Nat} {w : ListOf} (h : Wheel.Runs x T w v)
    (l : k≤(count w v).toNat) :
    let t := epoch T 64 w.length+poll (64*k)
    Rule30.run x t (site T 64 w.length-129+↑t)=decide (k=(count w v).toNat) := by
  have u := h.1.1.pin (k:=64*k) (by omega)
  rw [←Ruler.add] at u
  simpa only [show (64*k=64*(count w v).toNat)=(k=(count w v).toNat) by
    apply propext;omega] using u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
