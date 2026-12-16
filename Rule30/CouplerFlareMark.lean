import Rule30.CompassQueueFlareResendResult
import Rule30.WatchHeadCanalRefrainSource
import Rule30.WatchHeadCanalNeedleReject

/-! A 27-cell direct installation of the one-rule Siren table 0110.
The input is a single physical tap. Four newly written bits, in
tap order, form the literal flag on the same orbit at tick 170. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

def bits (b : Bool) := if b then 0x62f6c78 else 0x60f6c78
def board (n : Nat) (b : Bool) := Rounds.install n (bits b)
def code (n : Nat) := Rounds.code n (fun w => bits (w.head?.getD false))

variable (n : Nat) (b : Bool)

theorem placed : (code n).row [b]=board n b := Rounds.encoded ..

theorem top : Top (board n b) (site n) (bits b) := Rounds.initial n _

theorem rest : Port.Rest (board n b) (site n) :=
  ⟨Rounds.base n (bits b),(Rounds.packed (top n b) _).trans (by cases b <;> decide)⟩

theorem ready : Armed (board n b) (site n) := (rest n b).ready.armed

def sender := Rounds.clock n (bits b) 1 24 (Binary.age 0 [b])
  ((top n b).returns (k:=24) (by cases b <;> decide))

theorem loaded : Binary.Loaded (sender n b) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (bits b).testBit (24+i.val))=Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←top n b]
  change board n b (site n+↑(24:Nat)+↑i.val)=_
  congr 1;omega

theorem locate (r j : Nat)
    (h : Ray.walk (bits b >>> j) (2*2^r)=(bits b >>> j) ^^^ 1) :
    (sender n b).tap r=site n+↑j :=
  (sender n b).locate ((top n b).higher j) r h

theorem launch : (sender n b).tap 1=site n+21 ∧ board n b (site n+21)=b := by
  refine ⟨locate n b 1 21 (by cases b <;> decide +kernel),?_⟩
  rw [show site n+21=site n+↑(21:Nat) from rfl,top n b]
  cases b <;> decide

theorem toggle : Flare.Copy.flip (board n true) (site n+21)=board n false :=
  Retry.toggle n (j:=21) (by decide)

theorem taps :
    let c := sender n true
    c.tap 2=site n+19 ∧ c.tap 3=site n+18 ∧ c.tap 4=site n+16 ∧ c.tap 5=site n+13 :=
  ⟨locate n true 2 19 (by decide +kernel),locate n true 3 18 (by decide +kernel),
    locate n true 4 16 (by decide +kernel),locate n true 5 13 (by decide +kernel)⟩

def pins (t : Nat) : Word :=
  let y := run (board n true) t
  let c := sender n true
  [y (c.tap 2+↑t),y (c.tap 3+↑t),y (c.tap 4+↑t),y (c.tap 5+↑t)]

theorem reading (t i : Nat) :
    run (board n b) t (site n+↑i+↑t)=(Ray.walk (bits b) t).testBit i :=
  (top n b).run t i

theorem written : pins n 0=[true,true,true,true] ∧ pins n 170=Siren.flag := by
  obtain ⟨a,b,c,d⟩ := taps n
  have r (t : Nat) : pins n t=[(Ray.walk (bits true) t).testBit 19,
      (Ray.walk (bits true) t).testBit 18,(Ray.walk (bits true) t).testBit 16,
      (Ray.walk (bits true) t).testBit 13] := by
    rw [pins]
    rw [a,b,c,d]
    rw [←reading n true t 19,←reading n true t 18,←reading n true t 16,←reading n true t 13]
    rfl
  rw [r,r]
  decide +kernel

theorem moves (i : Nat) :
    let c := sender n true
    let k := Binary.elapsed program [true] i
    Binary.State c (current true i) k ∧ Binary.parse c 4 (c.row k) i (current true i).tape=true ∧
    ∃ d,0<d ∧ (∀ u,Binary.Move c [4] (c.row k) u ↔ u=d) ∧
      k+d=Binary.elapsed program [true] (i+1) ∧ Binary.State c (current true (i+1)) (k+d) := by
  unfold current
  rw [Flare.Focus.Path.successor]
  exact Binary.move (loaded n true) rfl (active (i+1))

theorem generated :
    Binary.elapsed program [true] 1=85 ∧ (current true 1).tape=Siren.flag ∧
    Binary.parse (sender n true) 4 ((sender n true).row 85) 1 Siren.flag=true ∧
    pins n 170=Siren.flag :=
  ⟨rfl,rfl,(moves n 1).2.1,(written n).2⟩

end Rule30.Coupler.FlareMark
