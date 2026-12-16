import Rule30.DoubleRelayBobbinTrackQuietBeamRun

/-! Once a launch is chosen, a fixed set of rays keeps sending the
same orientation and phase of 0110 packets at a fixed tick period.
This is a property of one unmodified Rule 30 orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word)
open TrackBeacon (clock)
set_option Elab.async false

def Locked (x : Row) (t : Nat) (a : Int) (n d : Nat) :=
  ∃j : Nat,j≤1 ∧ ∃v,∀r i : Nat,i≤n →
    Beam.Packet x (t+d*r+(j+2*i)) (a+↑(d*r)+↑(j+2*i)) v

theorem past {x : Row} {t n d : Nat} {a : Int} (g : Locked x t a n d) :
    Beam.Train x t a n := by
  obtain ⟨j,l,v,f⟩ := g
  refine ⟨j,l,v,fun i h => ?_⟩
  simpa using f 0 i h

theorem phase (w : Word) (k d r : Nat) (g : 2^(k+4)∣d)
    (u : Nat) (i : Int) (b : position k u-2≤i) :
    run (board w) (u+d*r) (i+↑(d*r))=run (board w) u i := by
  obtain ⟨s,h⟩ := Nat.dvd_mul_right_of_dvd g r
  have e : clock.tap (k+4)<i-↑u := by
    unfold position at b
    have d₁ : clock.tap (k+4)<clock.tap (k+3) := clock.decrease (k+3)
    have d₂ : clock.tap (k+3)<clock.tap (k+2) := clock.decrease (k+2)
    have d₃ : clock.tap (k+2)<clock.tap (k+1) := clock.decrease (k+1)
    omega
  have q := clock.periodic (age 0 w+u) (k+4) s (i-↑u) e
  rw [←h,Nat.add_assoc,clock.add,clock.add,show clock.P=1 from rfl,Nat.one_mul,
    Nat.one_mul,Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show i-↑u+↑(u+d*r)=i+↑(d*r) by omega] at q
  exact q

private theorem replay {w : Word} {k d : Nat} (g : 2^(k+4)∣d) (r u : Nat) (v : Bool) :
    Beam.Packet (board w) (u+d*r) (position k u+↑(d*r)) v ↔
      Beam.Packet (board w) u (position k u) v := by
  let a := position k u
  have f (m : Nat) (z : Int) (h : ↑m-2≤z) :
      run (board w) (u+d*r+m) (a+↑(d*r)+z)=run (board w) (u+m) (a+z) := by
    rw [Nat.add_right_comm,Int.add_right_comm]
    apply phase w k _ _ g
    dsimp only [a,position]
    omega
  have q0 := f 0 0 (by decide)
  have q1 := f 0 1 (by decide)
  have q2 := f 0 (-1) (by decide)
  have q3 := f 0 (-2) (by decide)
  have q4 := f 1 1 (by decide)
  have q5 := f 2 1 (by decide)
  have q6 := f 3 1 (by decide)
  have q7 := f 3 2 (by decide)
  simp only [Int.add_zero,Nat.add_zero,Int.add_neg_eq_sub] at q0 q1 q2 q3
  simp only [Beam.Packet,Beam.Bend,Beam.Across,Beam.Down,←show a=position k u from rfl,
    q0,q1,q2,q3,q4,q5,q6,q7]

theorem locked {w : Word} {k t d n : Nat} (g : 2^(k+4)∣d) :
    Locked (board w) t (position k t) n d ↔ Beam.Train (board w) t (position k t) n := by
  refine ⟨past,?_⟩
  rintro ⟨j,l,v,f⟩
  refine ⟨j,l,v,fun r i hi => ?_⟩
  have h := f i hi
  have e : position k t+↑(j+2*i)=position k (t+(j+2*i)) := by unfold position;omega
  rw [Nat.add_right_comm,Int.add_right_comm,e,replay g,←e]
  exact h

end Rule30.DoubleRelay.Bobbin.Track.Quiet
