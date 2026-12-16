import Rule30.TrackChimeSpindlePlate

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! A stationary five-zero test on every tick. The entire
prehistory agrees with a period-137 oscillator through the approach.
The high branch stays on this oscillator forever. -/

def due (m : Nat) := 65*(hops m-5)

theorem quiet (m : Nat) : Welcome.quiet (install m true) := by
  intro s
  have a := alignment m
  have p := (present m true).repeat (s/11)
  change Steer.Present (run (install m true) (11*(s/11)))
    (↑(marker m)+1*↑(s/11:Nat)) true at p
  rw [Welcome.line,show s=11*(s/11)+s%11 by omega,run_add,p.shield _ _ (by omega)]
  unfold Welcome.field Steer.wall Steer.base
  congr 2
  omega

theorem arrival (m : Nat) : Welcome.Arrival (install m false) (due m) := by
  have p := present m false
  have a := alignment m
  constructor
  · intro s l
    let k := s/65
    let d := s%65
    let r := hops m-k-4
    have v : s=65*k+d ∧ d<65 ∧ 2≤r := by unfold due at l;unfold d r k;omega
    have w := p.repeat k
    change Steer.Present (run (install m false) (65*k))
      (↑(marker m)+(-19)*↑k) false at w
    have g := Welcome.Trace.single (k:=r) w v.2.1 (.inl (by omega))
    have f : Welcome.Trace.flip r d=false := by rw [Welcome.Trace.flip,if_neg (by omega)]
    rw [f,Bool.xor_false,
      show (↑(marker m):Int)+(-19)*↑k-(19*↑r+3)=73 by unfold r;omega] at g
    rw [Welcome.line,v.1,run_add,g]
    unfold Welcome.field Steer.wall Steer.base
    congr 2
    omega
  · unfold Welcome.edge due
    omega
  have w := p.repeat (hops m-5)
  change Steer.Present (run (install m false) (65*(hops m-5)))
    (↑(marker m)+(-19)*↑(hops m-5:Nat)) false at w
  rw [show (↑(marker m):Int)+(-19)*↑(hops m-5:Nat)=95 by omega] at w
  exact w

theorem first (m : Nat) :
    Welcome.five (Welcome.line (install m false)) (due m+43) ∧
    ∀s<due m+43,¬Welcome.five (Welcome.line (install m false)) s :=
  (arrival m).first

theorem seen (m : Nat) (b : Bool) : Welcome.seen (install m b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(first m).1⟩ rfl
  exact iff_of_false (Welcome.silent (quiet m)) (by decide)

theorem unbounded (n : Nat) :
    n<due n ∧ (∀j : Int,j≤↑n → install n false j=install n true j) ∧
    (∀s≤n,Welcome.line (install n false) s=Welcome.line (install n true) s) := by
  have := alignment n
  have l : n<due n := by unfold due;omega
  refine ⟨l,?_,?_⟩
  · intro j a
    apply Classical.byContradiction
    intro h
    have := (only n j).mp h
    omega
  intro s h
  exact ((arrival n).clear s (by omega)).trans (quiet n s).symm

end Rule30.TrackChime.Spindle
