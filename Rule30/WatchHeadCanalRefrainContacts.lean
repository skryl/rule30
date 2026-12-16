import Rule30.WatchHeadCanalRefrainClock

import Rule30.WatchHeadCanalRefrainEdit

/-! Literal launch bits. The four second-generation output taps change
from 1001 at the generated head read to 0110 at the resulting write. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Chime (Input key)
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Clock)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

theorem taps :
    let c := sender n true
    c.tap 2=root n+↑(30:Nat) ∧
    c.tap 3=root n+↑(29:Nat) ∧
    c.tap 4=root n+↑(27:Nat) ∧
    c.tap 5=root n+↑(24:Nat) ∧
    c.tap 6=root n+↑(23:Nat) ∧
    c.tap 7=root n+↑(16:Nat) ∧
    c.tap 8=root n+↑(15:Nat) ∧
    c.tap 9=root n+↑(12:Nat) :=
  ⟨locate n true 2 30 (by decide +kernel),
    locate n true 3 29 (by decide +kernel),
    locate n true 4 27 (by decide +kernel),
    locate n true 5 24 (by decide +kernel),
    locate n true 6 23 (by decide +kernel),
    locate n true 7 16 (by decide +kernel),
    locate n true 8 15 (by decide +kernel),
    locate n true 9 12 (by decide +kernel)⟩

def firstFour (i : Nat) :=
  let c := sender n true
  (c.row i (c.tap 2),c.row i (c.tap 3),c.row i (c.tap 4),c.row i (c.tap 5))

def nextFour (i : Nat) :=
  let c := sender n true
  (c.row i (c.tap 6),c.row i (c.tap 7),c.row i (c.tap 8),c.row i (c.tap 9))

theorem writes :
    firstFour n 0=(false,false,false,true) ∧
    firstFour n 85=key ∧ firstFour n 91=key ∧
    nextFour n 91=(true,false,false,true) ∧ nextFour n 1439=key := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := taps n
  simp only [firstFour,nextFour,a,b,c,d,e,f,g,h,readAt]
  decide +kernel

theorem physical :
    pins n (run (place n true) 2878)=key := by
  obtain ⟨_,_,_,_,e,f,g,h⟩ := taps n
  have u := (writes n).2.2.2.2
  simp only [nextFour,e,f,g,h] at u
  exact u

theorem natural : revised n key=run (place n true) 2878 := by
  rw [←physical n,revised,pins]
  simp only [identity]

theorem dates :
    Binary.elapsed program [true] 0=0 ∧
    Binary.elapsed program [true] 1=85 ∧
    Binary.elapsed program [true] 2=91 ∧
    Binary.elapsed program [true] 3=1439 ∧
    (current true 1).tape=Siren.flag ∧
    (current true 2).tape=[true,true,false] ∧
    (current true 3).tape=[true,false]++Siren.flag ∧
    (current true 5).tape=Siren.flag++Siren.flag := by
  decide +kernel

theorem launches :
    let c := sender n true
    (∀d,Binary.Move c [4] (c.row 0) d ↔ d=85) ∧
    (∀d,Binary.Move c [4] (c.row 85) d ↔ d=6) ∧
    (∀d,Binary.Move c [4] (c.row 91) d ↔ d=1348) ∧
    Binary.parse c 4 (c.row 1439) 3 ([true,false]++Siren.flag)=true := by
  have a := (command n 0).2.2.2.1
  have b := (command n 1).2.2.2.1
  have c := (command n 2).2.2.2.1
  have e := (command n 3).2.1
  obtain ⟨f,g,h,k,_,_,l,_⟩ := dates
  simp only [f,g,h,k,l] at a b c e
  exact ⟨fun d => (a d).trans (by omega),fun d => (b d).trans (by omega),
    fun d => (c d).trans (by omega),e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
