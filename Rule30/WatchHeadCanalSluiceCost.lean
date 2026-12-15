import Rule30.WatchHeadCanalSluiceClock

/-! Exact length and time scales. Only a thirty-site moving band
is needed to fix the sign of the common receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open ForwardLoom.Scale (flips)
open ForwardLoom.Weave (trials)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)

theorem period : origin.P=1024 := by
  exact (Flare.Focus.power (Fast.raw program)).trans (by rfl)

private theorem startTop : Fast.Top (HeadSplit.header 10 336) (-18) 0x2a840000 := by
  intro i
  by_cases b : i<30
  · have h : ∀j : Fin 30,HeadSplit.header 10 336 (-18+↑j.val)=
        (0x2a840000:Nat).testBit j.val := by decide +kernel
    exact h ⟨i,b⟩
  rw [HeadSplit.above _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : (0x2a840000:Nat)<2^30)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))]

theorem top : Fast.Top origin.x (-18) 0x35670000 := startTop.run 1

set_option maxRecDepth 8192 in
private theorem returnTop : Watched.Control.Motion.Vault.Ray.walk 0x35670000 2048=0x35670000 ^^^ 1 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem lowTop : (Watched.Control.Motion.Vault.Ray.walk 0x35670000 1024).testBit 0=true := by decide +kernel

theorem polarity : Flare.Focus.sense origin 0=false := by
  have q := origin.change 1
  rw [Fast.Clock.row,period,show 1024*2^1=2048 from rfl] at q
  have a := Rightmost.unique q (top.changed returnTop)
  have g := top.run 1024 0
  rw [Int.natCast_zero,Int.add_zero,lowTop] at g
  rw [Flare.Focus.sense,a,Fast.Clock.row,period,show 1024*2^0=1024 from rfl,g]
  rfl

def scale (m : Nat) := 2^(24*m+65)

theorem deadline (m : Nat) : (station m).ticks=scale m := by
  change origin.P*budget m=scale m
  rw [period,budget,show 1024=2^10 from rfl,←Nat.pow_add,scale]
  congr 1
  omega

theorem script (m : Nat) :
    trials (station m).tape=2*scale m+1 ∧ flips (station m).tape=1 ∧
    (station m).threshold=scale m := by
  have g (w : ForwardLoom.Weave.Script) (k : Nat) :
      flips (ForwardLoom.Escort.guard k w)=flips w := by
    induction k with
    | zero => rfl
    | succ k h => exact h
  have f : (station m).program=[none,some false] := by
    change ForwardLoom.Escort.adjust (Flare.Focus.sense origin 0)
      [some (Flare.Focus.sense origin 0)]=_
    rw [polarity]
    rfl
  have a : (station m).reserve=scale m := deadline m
  refine ⟨?_,?_,(Nat.zero_add _).trans a⟩
  · rw [Station.tape,(ForwardLoom.Escort.balance _ true _).2,f,a];rfl
  rw [Station.tape,g,f];rfl

theorem geometry (m : Nat) :
    (station m).point=26185+49464*↑(scale m) ∧
    report m=83426+164530*scale m := by
  obtain ⟨h,g,_⟩ := ForwardLoom.Scale.layout (station m).tape (station m).threshold
  obtain ⟨u,v,w⟩ := script m
  rw [u,v] at h
  rw [u,v] at g
  unfold report residual Station.point
  rw [deadline]
  omega

theorem moment (xs : Word) :
    time xs=1024*(423*2^(12*(xs.length+weight xs)+45)-entry xs true) := by
  rw [time,period,age,rank,formula,show Queue.body payload+1=423 from rfl,
    show address xs=12*(xs.length+weight xs)+45 by unfold address index;omega,Nat.mul_comm _ 423]

theorem shortest :
    time []=15240181139021327360 ∧ travel []=21653307008397775872 ∧
    report 0=6070085604894865054844386 := by
  rw [travel,moment,deadline,(geometry 0).2]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
