import Rule30.CompassQueueFlareRetryRead

/-! The marked test after a miss samples the genuine appended one.
Neither of the diagnostic edits is part of the normal evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Fast (Clock)
open Ruler (frame)
open Prefix (alarm)
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (a b : Bool)

theorem sender :
    let q := clock n false b
    q.tap 4+↑(6:Nat)=site n+27 ∧
    q.row 3 (q.tap 4)=b ∧
    run (board n false b) 6 (site n+27)=b := by
  let q := clock n false b
  have t : q.tap 4+↑(6:Nat)=site n+27 := by
    rw [show q.tap 4=site n+↑(21:Nat) from secondTap n false b]
    omega
  have h := (top n false b).run 6 21
  rw [frame,show site n+↑(21:Nat)+↑(6:Nat)=site n+27 by omega] at h
  have z : (Ray.walk (fuel false b) 6).testBit 21=b := by cases b <;> decide
  rw [z] at h
  refine ⟨t,?_,h⟩
  rw [Clock.row,frame,show q.P*3=6 by rw [show q.P=2 from rfl],t]
  exact h

/-- Editing the intermediate write instead of the generated launch
makes the observed return earlier. This is a separate diagnostic. -/
theorem middleEdit :
    first (Copy.flip (run (board n false true) 6) (site n+27)) (386+26*n) := by
  have e : Rounds.waits (Rounds.testFlip 6 5 27 32) 0 (fuel false true)=true := by
    decide +kernel
  have q := Rounds.afterFlip (m:=0) (i:=6) (r:=5) (e:=27) (k:=32)
    (ready n false true) (top n false true) e (by decide) (by decide)
  rw [show 386+26*n=5+(11*32+11+flightTime n) by unfold flightTime;omega]
  exact q

theorem physical : (clock n false true).tap 7+↑(790:Nat)=pin n := by
  rw [childTap,pin];omega

theorem actual :
    let q := clock n false true
    q.Mark 2 0 (q.row 395) ∧ q.row 395 (q.tap 7)=false ∧
    run (board n false true) 790 (pin n)=false ∧ Key.polarity q 6=false := by
  let q := clock n false true
  have w := (top n false true).run 790 14
  have d : (Ray.walk (fuel false true) 790).testBit 14=false := by decide +kernel
  rw [d,frame,show site n+↑(14:Nat)+↑(790:Nat)=pin n by unfold pin;omega] at w
  have h : q.row 395 (q.tap 7)=false := by
    rw [Clock.row,frame,show q.P*395=790 by rw [show q.P=2 from rfl],
      show q.tap 7+↑(790:Nat)=pin n from physical n]
    exact w
  have age : q.E+395=launch 6 [true] := finalAge n false true
  exact ⟨(secondTrial n false true).2.mpr rfl,h,w,((Key.head age).mpr rfl).symm.trans h⟩

theorem disarmed : ¬(clock n false true).Mark 2 0 (fun i => edit n (i+790)) := by
  let q := clock n false true
  have a := Late.editedFrame q 395 6
  rw [show q.P*395=790 by rw [show q.P=2 from rfl],show 6+1=7 from rfl,
    show q.tap 7+↑(790:Nat)=pin n from physical n] at a
  have e : (fun i => edit n (i+790))=Late.damaged q 395 6 := a
  rw [e]
  have age : q.E+395=launch 6 [true] := finalAge n false true
  rintro ⟨j,u,_,p⟩
  exact Late.disarm age j u p

theorem firstDisarmed : ¬(clock n true true).Mark 2 0 (board n false true) := by
  let q := clock n true true
  have age : q.E+0=launch 0 [true,true] := rfl
  have h : Late.damaged q 0 0=board n false true := by
    rw [Late.damaged,q.zero,show 0+1=1 from rfl,
      show q.tap 1=site n+32 from firstTap n true true]
    exact retry n
  rw [←h]
  rintro ⟨j,u,_,p⟩
  exact Late.disarm age j u p

theorem detector :
    let q := clock n a b
    alarm.eventually (board n a b) ↔
      q.Mark 2 0 (q.row 0) ∨ q.Mark 2 0 (q.row (last a b)) := by
  dsimp only
  rw [verdict,(firstTrial n a b).2.1,(secondTrial n a b).2,Bool.or_eq_true_iff]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
