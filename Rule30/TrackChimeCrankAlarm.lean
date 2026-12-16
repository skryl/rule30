import Rule30.TrackChimeCrankTurn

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

/-! The station is intact on both complete outbound legs, with
an unbounded number of identical marker readings. A change to the
single direction cell at contact reverses the final decision. -/

def due (m : Nat) := T m+65*(hops m-5)

theorem earlier (m : Nat) (b : Bool) (s : Nat) (l : s≤T m) :
    Welcome.line (install m b) s=Welcome.field s 73 := by
  rw [Welcome.line,Welcome.field,show 25*(↑s:Int)=0+25*↑s by omega,←Steer.run_wall]
  apply light_cone
  intro i _ a
  have := bounds m
  rw [below _ _ _ (by omega),Steer.wall,Int.sub_zero]

theorem quiet (m : Nat) : Welcome.quiet (install m true) := by
  intro s
  have a := alignment m
  have p := (ready m).repeat (s/11)
  change Steer.Present (run (base m) (11*(s/11))) (↑(J m)+1*↑(s/11:Nat)) true at p
  have v : 73+10<(J m:Int) := by unfold J;omega
  rw [Welcome.line,sameEast,show s=11*(s/11)+s%11 by omega,run_add,p.shield _ _ (by omega)]
  unfold Welcome.field Steer.wall Steer.base
  congr 2
  omega

theorem phase (m : Nat) : ((destination m:Int)-25*↑(T m))%137=0 := by
  have := alignment m
  unfold destination T
  omega

theorem arrival (m : Nat) : Welcome.Arrival (install m false) (due m) := by
  have p := contact m false
  have a := alignment m
  have o := phase m
  constructor
  · intro s l
    by_cases f : s≤T m
    · exact earlier m false _ f
    let k := (s-T m)/65
    let d := (s-T m)%65
    let r := hops m-k-4
    have v : s=T m+65*k+d ∧ d<65 ∧ 2≤r := by unfold due at l;unfold d r k;omega
    have w := p.repeat k
    change Steer.Present (run (run (install m false) (T m)) (65*k))
      (↑(destination m)+(-19)*↑k) false at w
    have g := Welcome.Trace.single (k:=r) w v.2.1 (.inl (by omega))
    have e : Welcome.Trace.flip r d=false := by rw [Welcome.Trace.flip,if_neg (by omega)]
    rw [e,Bool.xor_false,
      show (↑(destination m):Int)+(-19)*↑k-(19*↑r+3)=73 by unfold r;omega] at g
    rw [Welcome.line,v.1,run_add,run_add,g]
    unfold Welcome.field Steer.wall Steer.base
    congr 2
    omega
  · unfold Welcome.edge due
    omega
  have w := p.repeat (hops m-5)
  change Steer.Present (run (run (install m false) (T m)) (65*(hops m-5)))
    (↑(destination m)+(-19)*↑(hops m-5:Nat)) false at w
  rw [←run_add,show (↑(destination m):Int)+(-19)*↑(hops m-5:Nat)=95 by omega] at w
  exact w

theorem first (m : Nat) :
    Welcome.five (Welcome.line (install m false)) (due m+43) ∧
    ∀s<due m+43,¬Welcome.five (Welcome.line (install m false)) s :=
  (arrival m).first

theorem seen (m : Nat) (b : Bool) : Welcome.seen (install m b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(first m).1⟩ rfl
  exact iff_of_false (Welcome.silent (quiet m)) (by decide)

theorem causal (m : Nat) (a b : Bool) :
    Welcome.seen (set (run (install m a) (T m)) (↑(destination m)+1) b) ↔ b=false := by
  rw [intervention]
  have shift (s : Nat) :
      Welcome.five (Welcome.line (run (install m b) (T m))) s ↔
      Welcome.five (Welcome.line (install m b)) (T m+s) := by
    simp only [Welcome.five,Welcome.line,←run_add,Nat.add_assoc]
  constructor
  · rintro ⟨s,p⟩
    exact (seen m b).mp ⟨_,(shift s).mp p⟩
  rintro rfl
  refine ⟨65*(hops m-5)+43,(shift _).mpr ?_⟩
  rw [←Nat.add_assoc]
  exact (first m).1

end Rule30.TrackChime.Crank
