import Rule30.WatchHeadCanalSproutLost
import Rule30.WatchHeadCanalSproutVeto
import Rule30.WatchHeadCanalSproutBirth
import Rule30.WatchHeadCanalSproutWrite
import Rule30.WatchHeadCanalSproutSkip
import Rule30.WatchHeadCanalSproutTwice

/-! Single-cell interventions use the actual moving taps at
the starts of the second, third and fourth commands. A second
intervention tests whether restoring one level suffices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (a : Bool)

theorem link {r j : Nat} (t : Nat) (h : (sender n a true false).tap r=root n+↑j) :
    Fork.cut (sender n a true false) r t=edit n a true false t j := by
  rw [Fork.cut,h,actual,edit]

theorem altered (t j : Nat) (l : t≤trigger a) :
    run (edit n a true false t j) (trigger a-t) (root n+↑(20:Nat)+↑(trigger a)) =
      (Ray.walk (Ray.walk (bits a true false) t ^^^ 2^j) (trigger a-t)).testBit 20 := by
  have h := Fork.switch (Fork.advance (upper n a true false) t) j
  rw [show root n+↑t+↑j=root n+↑j+↑t by omega] at h
  have q := Fork.advance h (trigger a-t) 20
  rw [show root n+↑t+↑(trigger a-t:Nat)+↑(20:Nat)=root n+↑(20:Nat)+↑(trigger a) by omega] at q
  exact q

def Stopped (r t : Nat) :=
  let x := sender n a true false
  let y := Fork.cut x r t
  let z := run y (trigger a-t)
  let p := x.tap 10+↑(trigger a)
  z p=false ∧ ¬x.Mark 4 3 (Fork.viewed x r t (trigger a-t)) ∧
    ¬Watched.alarm.eventually y

def Tested (r t : Nat) :=
  let x := sender n a true false
  let z := run (Fork.cut x r t) (trigger a-t)
  let p := x.tap 10+↑(trigger a)
  Stopped n a r t ∧ (flip z p) p=true ∧ ¬Watched.alarm.eventually (flip z p)

private theorem combine {r t j : Nat} (l : t≤trigger a) (b : r<9 ∨ r=10)
    (h : (sender n a true false).tap r=root n+↑j)
    (q : (Ray.walk (Ray.walk (bits a true false) t ^^^ 2^j) (trigger a-t)).testBit 20=false)
    (v : ¬Watched.alarm.eventually (edit n a true false t j))
    (w : ¬Watched.alarm.eventually (twice n a t j (trigger a-t))) :
    Tested n a r t := by
  dsimp only [Tested,Stopped]
  refine ⟨⟨?_,lost n a l b,?_⟩,?_,?_⟩
  · rw [link n a t h,finalTap,altered n a _ _ l,q]
  · rw [link n a t h];exact v
  · rw [flip,trial,if_pos rfl,link n a t h,finalTap,altered n a _ _ l,q]
    rfl
  rw [link n a t h,finalTap]
  rw [twice,Nat.add_sub_of_le l] at w
  exact w

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem veto : Stopped n a 10 (trigger a) := by
  have h : run (sender n a true false).x (trigger a)
      ((sender n a true false).tap 10+↑(trigger a))=true := (generated n a).2.2
  refine ⟨?_,lost n a (Nat.le_refl _) (.inr rfl),?_⟩
  · rw [Nat.sub_self,run,Fork.flipValue,h]
    rfl
  rw [link n a _ (finalTap n a)]
  cases a
  · exact stopLate n
  exact stopEarly n

theorem birth : Tested n a 10 (fresh a) := by
  apply combine n a (by cases a <;> decide) (.inr rfl) (finalTap n a)
  · cases a <;> decide +kernel
  · cases a
    · exact birthLate n
    exact birthEarly n
  cases a
  · exact birthTwiceLate n
  exact birthTwiceEarly n

theorem skip : Tested n a 7 (fresh a) := by
  apply combine n a (by cases a <;> decide) (.inl (by decide)) (literals n a true false).2.2.1
  · cases a <;> decide +kernel
  · cases a
    · exact skipLate n
    exact skipEarly n
  cases a
  · exact skipTwiceLate n
  exact skipTwiceEarly n

theorem write : Tested n a 4 (writer a) := by
  apply combine n a (by cases a <;> decide) (.inl (by decide)) (literals n a true false).2.1
  · cases a <;> decide +kernel
  · cases a
    · exact writeLate n
    exact writeEarly n
  cases a
  · exact writerTwiceLate n
  exact writerTwiceEarly n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
