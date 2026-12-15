import Rule30.ForwardLoomFunnelMount
import Rule30.WatchHeadCanalWitness
import Rule30.CompassQueueFlareFocusAge

/-! A period divisible by 13 phase-locks every raw command
to the ordinary oscillator. The 533-cell wall supports every
dyadic calibration of this longer moving period. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
open Tower.Sentry.Canal (ground Lower)
open Tower.Sentry

def cadence := 208
def extra : Nat → Nat
  | 52 | 65 | 117 | 234 | 299 | 325 | 468 | 481 => 1
  | 208 => 13
  | 416 => 5
  | 260 => 2
  | 273 => 3
  | _ => 0
def probe (r : Int) (t : Nat) :=
  533*(t+(-r).toNat+1)+extra (t%533)
def witness (r : Int) (t : Nat) := (r+↑(probe r t)+↑t).toNat

theorem reduce (j : Nat) :
    (cadence*2^j)%533=(cadence*2^(j%60))%533 := by
  rw [Nat.mul_mod,Canal.residue,←Nat.mul_mod]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem distinct : ∀ j : Fin 60,
    let t := (cadence*2^j.val)%533
    ground t (extra t)≠ground 0 (t+extra t) := by decide +kernel

theorem mismatch (j : Nat) :
    let t := cadence*2^j
    ground t (extra (t%533))≠ground 0 (t%533+extra (t%533)) := by
  have h := distinct ⟨j%60,by omega⟩
  dsimp only at h ⊢
  rw [←reduce] at h
  simp only [ground,Canal.field,show (cadence*2^j%533)%13=cadence*2^j%13 by omega] at h
  exact h

theorem changed {x : Row} (h : Lower x 0 0) (r : Int) (j : Nat) :
    frame x (cadence*2^j) (r-↑(witness r (cadence*2^j)))≠
      x (r-↑(witness r (cadence*2^j))) := by
  let t := cadence*2^j
  have a : t≤probe r t := by unfold probe;omega
  have v (u : Nat) : r-↑(witness r u)=0-↑(probe r u)-↑u := by unfold witness probe;omega
  rw [v t,frame,Int.sub_add_cancel,h.unreached _ _ a,
    show (0:Int)-↑(probe r t)-↑t=0-↑(t+probe r t:Nat) by omega,h]
  rw [←Canal.period,←Canal.period 0,
    show probe r t%533=extra (t%533)%533 by unfold probe;omega,
    show (t+probe r t)%533=(t%533+extra (t%533))%533 by unfold probe;omega,
    Canal.period,Canal.period 0]
  exact mismatch j

def upper := 32
def field := Canal.lay 0 0 upper

theorem top : Fast.Top field 1 upper := by
  intro i
  exact Canal.upper 0 0 upper i

def ref : Fast.Clock where
  x := field
  d := 1
  P := cadence
  E := 0
  H := top.returns (k:=0) (by decide +kernel)
  B j := witness 1 (cadence*2^j)
  L := changed (Canal.lower _ _ _) 1

theorem raw : ref.table 5 ref.x=[true,true,true,true,true] := by
  change [frame field (cadence-1) (1+↑(1:Nat)),frame field (cadence-1) (1+↑(2:Nat)),
    frame field (cadence-1) (1+↑(3:Nat)),frame field (cadence-1) (1+↑(4:Nat)),
    frame field (cadence-1) (1+↑(5:Nat))]=_
  rw [top.run,top.run,top.run,top.run,top.run]
  decide +kernel

end Rule30.ForwardLoom.Funnel
