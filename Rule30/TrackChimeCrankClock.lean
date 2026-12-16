import Rule30.TrackChimeCrankLive

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! A generic moving clock for any finite middle, exact
period-137 left plate and literal Uniform right half. -/

open Ruler (frame)
open TrackUniform (gate)

structure Mount (U w : Word) where
  x : Row
  d : Nat
  n : Nat
  lower : ∀i : Int,i< -↑n → x i=Steer.base i
  upper : ∀i : Int,↑d≤i → x i=TrackUniform.row U w (i-↑d)

variable {U u : Word} (a : Mount U u)

def Mount.seek (p : Nat) :=
  Odometer.first (Cycle.delta a.x a.d p) (a.d+a.n+2*p+191)

theorem Mount.returns :
    ∀i≥(a.d:Int),frame a.x (TrackUniform.gate U u).P i=a.x i := by
  intro i h
  have e : ∀j≥(a.d:Int),a.x j=HiddenTile.Fir.view (TrackUniform.row U u) (-↑a.d) j := by
    intro j l
    rw [a.upper _ l,HiddenTile.Fir.view]
    congr 1;omega
  rw [Ruler.same e _ _ h,frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,a.upper _ h,
    show -(a.d:Int)+(i+↑(TrackUniform.gate U u).P)=i-↑a.d+↑(TrackUniform.gate U u).P by omega,←frame]
  exact Cycle.source _ _ _ (by omega)

theorem dyadic (U u : Word) (j : Nat) : ((TrackUniform.gate U u).P*2^j)%137≠0 := by
  rw [TrackUniform.period,TrackTriplet.ticks,←Nat.pow_add,←Nat.pow_add]
  exact Spindle.dyadic _

private theorem unique : ∀r : Fin 137,
    (∀k : Fin 7,Steer.base (↑k.val-53-↑r.val)=Steer.base (↑k.val-53)) → r.val=0 :=
  by decide +kernel

theorem Mount.difference (p : Nat) (l : p%137≠0) :
    frame a.x p ((a.d:Int)-↑(a.seek p))≠a.x ((a.d:Int)-↑(a.seek p)) := by
  intro e
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (Cycle.delta a.x a.d p) (a.d+a.n+2*p+191)
  have same : Cycle.delta a.x a.d p (a.seek p)=false := by
    rw [Cycle.delta,e,Bool.xor_self]
  have endAt : a.seek p=a.d+a.n+2*p+191 := last same
  have r : ((24*p)%137)=0 := by
    apply unique ⟨24*p%137,by omega⟩
    intro k
    let j := a.d+53+137*((2*p+a.n)/137+1)-k.val
    have u := k.isLt
    have w : j<a.seek p ∧ (a.d:Int)-j+2*p< -↑a.n := by unfold j;omega
    have v := prior j w.1
    have c : frame a.x p ((a.d:Int)-↑j)=run (Steer.wall 0) p ((a.d:Int)-↑j+↑p) := by
      apply light_cone
      intro i _ q
      rw [a.lower _ (by omega),Steer.wall,Int.sub_zero]
    rw [Cycle.delta,c,Steer.run_wall,a.lower _ (by omega)] at v
    have z := (show ∀s t : Bool,(s ^^ t)=false → s=t by decide) _ _ v
    apply Eq.trans _ (z.trans _)
    · unfold Steer.wall Steer.base
      dsimp only
      unfold j
      congr 2;omega
    unfold Steer.base j
    congr 2;omega
  omega

def Mount.device : Rotor.Front.Pair.Compass.Queue.Fast.Clock where
  x := a.x
  d := a.d
  P := (TrackUniform.gate U u).P
  E := 0
  B j := a.seek ((TrackUniform.gate U u).P*2^j)
  H := a.returns
  L j := a.difference _ (dyadic _ _ j)

def mount (m : Nat) (b : Bool) : Mount Spindle.P (word m b) where
  x := install m b
  d := 2167
  n := 0
  lower := fun j l => below _ _ _ (by have := bounds m;omega)
  upper := free m b

end Rule30.TrackChime.Crank
