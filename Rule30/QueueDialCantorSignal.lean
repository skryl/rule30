import Rule30.QueueDialCantorRun

/-! One physical acceptance bit supplies the Flare. Each candidate tap on this same orbit passes through the protected field and is within range of a pulse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


variable (P w : Word) (h j : Nat)
def ray := address P w h j+↑(launch P w h)
def gap := (anchor P w h-ray P w h j).toNat

theorem route :
    (Quota.window P w h →
      Hit (trace (row P w h) 2) (due P w h) ∧
      Flare.Cut.PulseAt (run (row P w h) (launch P w h)) (anchor P w h) false) ∧
    (¬Quota.window P w h →
      Quiet (trace (row P w h) 2) ∧
      ∀s z,z<place P w h-9 → run (row P w h) (opening P w h+5+s) z=
        Flare.bit (38+z+39*↑(opening P w h+5+s:Nat))) := by
  rw [installed]
  exact (Quota.calibration P w (bundle P w h) h (cycles P w h)).2

theorem detects : Quota.alarm (row P w h) ↔ Quota.window P w h := by
  rw [installed]
  exact Quota.detects P w (bundle P w h) h (cycles P w h)

theorem mod11 : duration P w h%11=0 := Quota.time _ _ _

theorem bare : (38+anchor P w h+39*↑(launch P w h))%143=47 := by
  have := mod11 P w h
  unfold launch opening delay anchor place Lead.pin;omega

theorem flank : Base (run (row P w h) (launch P w h)) (anchor P w h) 47 := by
  by_cases a : Quota.window P w h
  · exact ((route P w h).1 a).2.1
  intro z g
  rw [show launch P w h=opening P w h+5+23 by unfold launch;omega,
      ((route P w h).2 a).2 _ _ (by unfold anchor at *;omega)]
  have := bare P w h
  exact Flare.same (by unfold launch at *;omega)

private theorem falls (c : Clock) (k : Nat) : c.tap k+↑k<c.d := by
  induction k with
  | zero =>
    have p : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro g
      exact (c.change 0).1 (c.fixed _ _ g)
    omega
  | succ k ih => have := c.decrease k;omega

theorem distant :
    ray P w h j+37*↑(duration P w h)+5*↑(count h)+200≤anchor P w h := by
  have z : address P w h j+↑(boost P w h+(j+1):Nat)<
      place P w h+↑(Quota.cost (Quota.code P w h))+37-↑(delay P w h) :=
    falls (layout P w h).runner (boost P w h+(j+1))
  have d : duration P w h=Quota.cost (Quota.code P w h)+1 := rfl
  unfold ray launch opening anchor
  unfold boost at z
  unfold count;omega

private theorem upper (c : Clock) (t k : Nat) (a : Int)
    (e : Binary.Drift.West (run c.x t) a 143) :
    a<c.tap (k+1)+↑t+4*↑(c.P*2^k) := by
  have v := Binary.Drift.rightmost e (Tide.moved c t (k+1))
  rw [Nat.pow_succ,←Nat.mul_assoc] at v
  omega

private theorem boardOf (q : Seal.Layout) : q.runner.x=q.board := rfl

theorem near : anchor P w h-144<ray P w h j+4*↑(stride P w h j) := by
  let c := (layout P w h).runner
  have a : Binary.Drift.West (run c.x (launch P w h)) (anchor P w h-144) 143 := by
    refine ⟨by decide,?_⟩
    intro i g
    rw [boardOf,←installed,flank P w h _ (by omega),flank P w h _ (by omega)]
    exact Flare.same (by omega)
  have z := upper c (launch P w h) (boost P w h+j) _ a
  have p : c.P=basePeriod P w h := rfl
  rw [p,Nat.pow_add,←Nat.mul_assoc,Nat.add_assoc] at z
  have b : anchor P w h-144<ray P w h j+4*↑(basePeriod P w h*2^boost P w h*2^j) := z
  unfold stride pace
  rw [Nat.mul_assoc 143,Nat.mul_assoc 143]
  omega

theorem spaced :
    anchor P w h=ray P w h j+↑(gap P w h j) ∧
    37*duration P w h+5*count h+200≤gap P w h j ∧ gap P w h j≤4*stride P w h j+144 := by
  have a := distant P w h j
  have g := near P w h j
  unfold gap;omega

theorem starting (l : j≤h) : 65<address P w h j+↑(delay P w h) := by
  have f := (large P w h j l).2
  have s : station P w h=duration P w h+1+delay P w h := rfl
  have g := near P w h j
  unfold ray launch opening anchor place Lead.pin at g
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
