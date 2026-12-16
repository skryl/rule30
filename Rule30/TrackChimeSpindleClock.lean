import Rule30.TrackChimeSpindleLive

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! A period-137 western plate supplies a moving-clock witness at
every required dyadic period. No periodic-tail extension or modification
to the literal input is needed. -/

open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open TrackUniform (gate)

def period (m : Nat) (b : Bool) := (gate P (word m b)).P
def seek (m : Nat) (b : Bool) (p : Nat) :=
  Odometer.first (Cycle.delta (install m b) 599 p) (2*p+790)

theorem free (m : Nat) (b : Bool) (i : Int) (h : 599≤i) :
    install m b i=east m b (i-599) := by rw [install,if_neg (by omega)]

theorem returns (m : Nat) (b : Bool) :
    ∀i≥(599:Int),frame (install m b) (period m b) i=install m b i := by
  intro i h
  have e : ∀j≥(599:Int),install m b j=HiddenTile.Fir.view (east m b) (-599) j := by
    intro j l
    rw [free _ _ _ l,HiddenTile.Fir.view]
    congr 1;omega
  rw [Ruler.same e _ _ h,frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,free _ _ _ h,
    show (-599:Int)+(i+↑(period m b))=i-599+↑(period m b) by omega,←frame]
  exact Cycle.source _ _ _ (by omega)

theorem dyadic (j : Nat) : 2^j%137≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

theorem offset (m : Nat) (b : Bool) (j : Nat) : (period m b*2^j)%137≠0 := by
  rw [period,TrackUniform.period,TrackTriplet.ticks,←Nat.pow_add,←Nat.pow_add]
  exact dyadic _

private theorem unique : ∀r : Fin 137,
    (∀k : Fin 7, Steer.base (↑k.val-53-↑r.val)=Steer.base (↑k.val-53)) → r.val=0 :=
  by decide +kernel

theorem difference (m : Nat) (b : Bool) (p : Nat) (l : p%137≠0) :
    frame (install m b) p (599-↑(seek m b p))≠install m b (599-↑(seek m b p)) := by
  intro e
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (Cycle.delta (install m b) 599 p) (2*p+790)
  have same : Cycle.delta (install m b) 599 p (seek m b p)=false := by
    rw [Cycle.delta,e,Bool.xor_self]
  have endAt : seek m b p=2*p+790 := last same
  have r : ((24*p)%137)=0 := by
    apply unique ⟨24*p%137,by omega⟩
    intro k
    let j := 652+137*(2*p/137+1)-k.val
    have u := k.isLt
    have w : j<seek m b p ∧ 599-(j:Int)+2*p<599 := by unfold j;omega
    have a := prior j w.1
    have c : frame (install m b) p (599-j)=run (Steer.wall 0) p (599-↑j+↑p) := by
      apply light_cone
      intro i _ v
      rw [below _ _ _ (by omega),Steer.wall,Int.sub_zero]
    rw [Cycle.delta,c,Steer.run_wall,below _ _ _ (by omega)] at a
    have z := (show ∀u v : Bool,(u ^^ v)=false → u=v by decide) _ _ a
    apply Eq.trans _ (z.trans _)
    · unfold Steer.wall Steer.base
      dsimp only
      unfold j
      congr 2;omega
    unfold Steer.base j
    congr 2;omega
  omega

def device (m : Nat) (b : Bool) : Rotor.Front.Pair.Compass.Queue.Fast.Clock where
  x := install m b
  d := 599
  P := period m b
  E := 0
  B j := seek m b (period m b*2^j)
  H := returns m b
  L j := difference m b _ (offset m b j)

end Rule30.TrackChime.Spindle
