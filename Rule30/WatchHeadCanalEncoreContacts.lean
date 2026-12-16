import Rule30.WatchHeadCanalEncoreMoves

import Rule30.WatchHeadCanalEncoreEdit

/-! The two runs share every displayed address. One has a literal
first flag, the other has 1010 at that launch. Both have a literal
second flag, with a generated mark and a high on the reread tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Chime (Input key)
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Clock)
set_option maxRecDepth 2600
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (m a : Bool)

theorem locate (r j : Nat)
    (h : Ray.walk (bits m a >>> j) (2*2^r)=(bits m a >>> j) ^^^ 1) :
    (sender m a).tap r=root 0+↑j := by
  have u : Fast.Top (sender m a).x (root 0) (bits m a) := upper m a
  exact (sender m a).locate (u.higher j) r h

private theorem here (r j : Nat)
    (h : Ray.walk (phaseBits m >>> j) (4*2^r)=(phaseBits m >>> j) ^^^ 1) :
    (suffix m).tap r=phaseBase+↑j := by
  have u : Fast.Top (suffix m).x phaseBase (phaseBits m) := fresh m
  exact (suffix m).locate (u.higher j) r h

theorem input :
    (sender m a).tap 1=root 0+↑(31:Nat) ∧ place 0 m a ((sender m a).tap 1)=a := by
  rw [locate m a 1 31 (by cases m <;> cases a <;> decide +kernel),upper]
  exact ⟨rfl,by cases m <;> cases a <;> decide +kernel⟩

theorem taps :
    let c := sender m true
    c.tap 2=root 0+↑(29:Nat) ∧
    c.tap 3=root 0+↑(28:Nat) ∧
    c.tap 4=root 0+↑(23:Nat) ∧
    c.tap 5=root 0+↑(22:Nat) ∧
    c.tap 6=root 0+↑(20:Nat) ∧
    c.tap 7=root 0+↑(16:Nat) ∧
    c.tap 8=root 0+↑(15:Nat) ∧
    c.tap 9=root 0+↑(13:Nat) ∧
    c.tap 10=root 0+↑(11:Nat) :=
  ⟨locate m true 2 29 (by cases m <;> decide +kernel),
    locate m true 3 28 (by cases m <;> decide +kernel),
    locate m true 4 23 (by cases m <;> decide +kernel),
    locate m true 5 22 (by cases m <;> decide +kernel),
    locate m true 6 20 (by cases m <;> decide +kernel),
    locate m true 7 16 (by cases m <;> decide +kernel),
    locate m true 8 15 (by cases m <;> decide +kernel),
    locate m true 9 13 (by cases m <;> decide +kernel),
    locate m true 10 11 (by cases m <;> decide +kernel)⟩

theorem suffixTaps :
    let c := suffix m
    c.tap 1=phaseBase+↑(29:Nat) ∧
    c.tap 2=phaseBase+↑(28:Nat) ∧
    c.tap 3=phaseBase+↑(23:Nat) ∧
    c.tap 4=phaseBase+↑(22:Nat) ∧
    c.tap 5=phaseBase+↑(20:Nat) ∧
    c.tap 6=phaseBase+↑(16:Nat) ∧
    c.tap 7=phaseBase+↑(15:Nat) ∧
    c.tap 8=phaseBase+↑(13:Nat) ∧
    c.tap 9=phaseBase+↑(11:Nat) :=
  ⟨here m 1 29 (by cases m <;> decide +kernel),
    here m 2 28 (by cases m <;> decide +kernel),
    here m 3 23 (by cases m <;> decide +kernel),
    here m 4 22 (by cases m <;> decide +kernel),
    here m 5 20 (by cases m <;> decide +kernel),
    here m 6 16 (by cases m <;> decide +kernel),
    here m 7 15 (by cases m <;> decide +kernel),
    here m 8 13 (by cases m <;> decide +kernel),
    here m 9 11 (by cases m <;> decide +kernel)⟩

theorem readAt (j t : Nat) :
    (sender m a).row t (root 0+↑j)=(Ray.walk (bits m a) (2*t)).testBit j :=
  (upper m a).run (2*t) j

def firstFour :=
  let c := sender m true
  (c.row 179 (c.tap 3),c.row 179 (c.tap 4),c.row 179 (c.tap 5),c.row 179 (c.tap 6))

def nextFour (i : Nat) :=
  let c := sender m true
  (c.row i (c.tap 7),c.row i (c.tap 8),c.row i (c.tap 9),c.row i (c.tap 10))

def miss : Input := (true,false,true,false)

private def plainBits : Nat := forkNat% 0x1a9c85b13c8
private def offsetBits : Nat := forkNat% 0x1a9db967144
canalWalk plainAfter plainBits 5774 1024
canalWalk offsetAfter offsetBits 5774 1024

private theorem atCopy : Ray.walk (bits m true) (2*2887)=
    if m then offsetAfter else plainAfter := by
  cases m
  · exact plainAfter_certified
  exact offsetAfter_certified

theorem generated :
    let c := sender m true
    c.row 0 (c.tap 2)=false ∧
    c.row 9 (c.tap 2)=true ∧
    (sender m false).row 9 (c.tap 2)=false ∧
    firstFour m=(if m then miss else key) ∧
    c.row 191 (c.tap 4)=true ∧
    nextFour m 191≠key ∧ nextFour m 2887=key := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := taps m
  simp only [firstFour,nextFour,a,b,c,d,e,f,g,h,i,readAt]
  rw [atCopy]
  cases m <;> decide +kernel

theorem physical : pins 0 (run (place 0 m true) 5774)=key := by
  obtain ⟨_,_,_,_,_,f,g,h,i⟩ := taps m
  have u := (generated m).2.2.2.2.2.2
  simp only [nextFour,f,g,h,i] at u
  unfold Clock.row Ruler.frame at u
  rw [show (sender m true).x=place 0 m true from rfl,
    show (sender m true).P=2 from rfl,show 2*2887=5774 by decide] at u
  unfold pins loc
  exact u

theorem natural : revised 0 m true key=run (place 0 m true) 5774 := by
  rw [←physical m,revised,pins]
  simp only [identity]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
