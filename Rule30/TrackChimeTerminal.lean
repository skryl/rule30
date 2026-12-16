import Rule30.TrackChimeSignal

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

namespace Order

theorem centre (a : iterateSource CTS.next (boundary P w) j=Timing.warning P) :
    tone P w j=18 := by
  have b := (ForwardLoom.Trio.high P w j).mpr (warn_triple a).1
  have h := (Walker.follows _ _ _ (ForwardLoom.Trio.alive b)).1
  change first w+(arm P w j).elapsed=launch (3*j) (tape P w j) at h
  have g : tape P w j=Timing.ten := congrArg CTS.Config.tape a
  rw [tone,moment,←Nat.add_assoc,h,g,formula,headSkip,
      Nat.mul_comm 3 (2^(3*j)),←Nat.mul_add,Nat.mul_mod,power,phaseTwo a]
  decide +kernel

private theorem modal (x : Nat) :
    value x 0 10=22 ∧ value x 6 12=27 ∧ value x 2 10=13 ∧ value x 4 10=22 := by
  change value 0 0 10=22 ∧ value 0 6 12=27 ∧ value 0 2 10=13 ∧ value 0 4 10=22
  decide +kernel

theorem terminal (a : series P w i j (j+10) (j+20)) (z : j-i=10 ∨ j-i=12)
    (b : iterateSource CTS.next (boundary P w) j=Timing.warning P) :
    tune (tone P w i) (tone P w j) (tone P w (j+10)) (tone P w (j+20)) := by
  obtain ⟨r,s,t⟩ := a
  have u := phaseTwo b
  have g := centre b
  obtain ⟨e,f,m,n⟩ := modal (extra P)
  have d : startGap ((moment P w j-moment P w i)%35) := by
    rw [gapValue r]
    rcases z with z|z
    · rw [show i%8=0 by omega,z]
      exact .inl e
    rw [show i%8=6 by omega,z]
    exact .inr f
  have a1 := gapValue s
  rw [u,Nat.add_sub_cancel_left,m] at a1
  have a2 := gapValue t
  rw [show (j+10)%8=4 by omega,show j+20-(j+10)=10 by omega,n] at a2
  have := increasing P w r.2.1
  have := increasing P w s.2.1
  have := increasing P w t.2.1
  unfold tone at g
  unfold startGap at d
  unfold tune tone
  omega

theorem complete (hP : 0<P.length) (r : Drain P w) :
    ∃i j,series P w i j (j+10) (j+20) ∧
      tune (tone P w i) (tone P w j) (tone P w (j+10)) (tone P w (j+20)) ∧
      Ends (boundary P w) (j+30) := by
  obtain ⟨i,d,h,u,a⟩ := warningFour hP r
  obtain ⟨v,x,y⟩ := warn_triple a
  have m : series P w i (i+d) (i+d+10) (i+d+20) :=
    ⟨pair hP u v (by omega) (by omega),
      pair hP v x (by omega) (by omega),pair hP x y (by omega) (by omega)⟩
  exact ⟨i,i+d,m,terminal m (by omega) a,(warn_ends hP).earlier a (by decide)⟩

end Order

end Rule30.TrackChime
