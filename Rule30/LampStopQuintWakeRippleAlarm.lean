import Rule30.LampStopQuintWakeRippleMath
import Rule30.LampStopQuintWakeMeetFirst

/-!
Stationary overflow for an arbitrary number of physical full adders.
A stage costs either 12 or 13 periods. Allocate 208 periods per digit
including transport, plus one initial period. Offset the launch point
by the spare periods so the receiver and its entire preparation depend
on operand width alone. The offset uses only the equality flags, never
the initial carry or the value of an equal pair.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple
open Meet.Filter (AtPort close cutoff First translated rings hit)
open HiddenTile.Restart (Past)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {x y : Row} {c : Bool} {n t : Nat} {w : List Digit}

def cycles : List Digit → Nat
  | [] => 0
  | p::w => (if p.1=p.2 then 12 else 13)+cycles w

def slack (w : List Digit) := 208*w.length+1-cycles w
def date (n : Nat) := 180*(208*n+1)
def offset (w : List Digit) : Int := ↑(distance w) + 60*↑(slack w)

def rail (x : Row) (w : List Digit) :=
  translated (load x w) (-↑(distance w)) (slack w)

def meter (x : Row) (w : List Digit) := close (date w.length) (rail x w)

theorem budget (w : List Digit) :
    time w=180*cycles w ∧ 12*w.length≤cycles w ∧ cycles w≤13*w.length := by
  induction w with
  | nil => simp [time,cycles]
  | cons p w ih =>
    rw [time,ticks,cycles,List.length_cons]
    split <;> omega

theorem space (w : List Digit) :
    time w+180*slack w=date w.length ∧ 5*time w+16≤60*slack w := by
  have := budget w
  unfold slack date
  omega

theorem reaches (h : Pair x 0 true c) (w : List Digit) :
    AtPort (rail x w) (date w.length) (carry c w) := by
  rw [← (space w).1]
  exact Meet.Filter.present (Meet.Filter.transport (finish h w) (clock w) (space w).2)

theorem alarm (h : Pair x 0 true c) (w : List Digit) :
    rings (meter x w) ↔
    2^w.length ≤ c.toNat+operand Prod.fst w+operand Prod.snd w :=
  (reaches h w).signal.trans (overflow c w)

theorem whenFirst (h : Pair x 0 true c) (w : List Digit) (t : Nat) :
    First (meter x w) t ↔
    2^w.length ≤ c.toNat+operand Prod.fst w+operand Prod.snd w ∧ t=date w.length+172 := by
  rw [← overflow]
  exact (reaches h w).event

theorem position (x : Row) (w : List Digit) (j : Int) :
    rail x w j=load x w (j-offset w) := by
  unfold rail translated offset
  congr 1
  omega

theorem observe (x : Row) (w : List Digit) (j : Int) (a : t≤time w) (l : 0≤j) :
    run (meter x w) t j=run (load x w) t (j-offset w) := by
  rw [meter,Meet.Filter.front (by unfold cutoff;have := (space w).1;omega)]
  clear a l
  induction t generalizing j with
  | zero => exact position _ _ _
  | succ t ih =>
    rw [run,step,localRule,run,step,localRule,ih,ih,ih,
      show j-1-offset w=j-offset w-1 by omega, show j+1-offset w=j-offset w+1 by omega]

end Rule30.LampStop.Quint.Wake.Ripple
