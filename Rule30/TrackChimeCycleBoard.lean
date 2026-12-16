import Rule30.TrackChimeCycleApex
import Rule30.TrackUniformTransport

/-! A fixed-control stationary register and the literal eight-rule
source can coexist. The initial eastern data are unchanged. The
moving-clock search now uses the whole initial row. -/
namespace Rule30.TrackChime.Cycle
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view)
open Ruler (frame)
open Fast (Clock)
open TrackUniform (gate pack)
open DoubleRelay.Bobbin.Track hiding frame
open Latch (table)
set_option Elab.async false
set_option maxHeartbeats 1500000

structure Board (P w : Word) where
  x : Row
  R : Nat
  d : Nat
  pulse : Active x R
  short : 2*R≤(gate P w).P
  width : d≤R
  data : ∀i : Int,↑d≤i → x i=TrackUniform.row P w (i-↑d)

variable {P w : Word}

theorem large (P w : Word) : 2147483648≤(gate P w).P := by
  rw [TrackUniform.period,TrackTriplet.ticks]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact Nat.pow_le_pow_right (n:=2) (by decide) (show 31≤192*P.length+284 by omega)

def station (P w : Word) (b : Bool) : Board P w where
  x := install b (TrackUniform.row P w)
  R := 17036
  d := 38
  pulse := active (ready _ _)
  short := Nat.le_trans (by decide) (large ..)
  width := by decide
  data := east b (TrackUniform.row P w)

theorem source (P w : Word) :
    ∀i≥(0:Int),frame (TrackUniform.row P w) (gate P w).P i=TrackUniform.row P w i := by
  have e : TrackUniform.row P w=(gate P w).e.seed := TrackOrigin.literalRow _ _
  rw [e]
  exact returns _ (gate P w).e.ready _

namespace Board
variable (a : Board P w)

theorem region (t : Nat) (i : Int) (h : ↑a.d≤i) :
    frame a.x t i=frame (TrackUniform.row P w) t (i-↑a.d) := by
  have e : ∀j≥(a.d:Int),a.x j=view (TrackUniform.row P w) (-↑a.d) j := by
    intro j l
    rw [a.data _ l,view]
    congr 1;omega
  rw [Ruler.same e _ _ h,frame,HiddenTile.Fir.view_run,view,frame]
  congr 1;omega

theorem returns :
    ∀i≥(a.d:Int),frame a.x (gate P w).P i=a.x i := by
  intro i h
  rw [a.region _ _ h,a.data _ h,source _ _ _ (by omega)]

def device := clock a.x a.R (gate P w).P 0 a.d a.pulse a.short a.returns

theorem lower (j : Nat) :
    -↑((gate P w).P*2^j:Nat)-2*↑a.R≤a.device.tap j := by
  have h := location 0 j a.pulse a.short a.returns
  exact h.resolve_right (by omega)

theorem upper (j : Nat) : a.device.tap j≤↑a.d := by
  change (a.d:Int)-↑(a.device.distance j)≤_
  omega

end Board
end Rule30.TrackChime.Cycle
