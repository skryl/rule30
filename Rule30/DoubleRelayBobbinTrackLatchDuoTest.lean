import Rule30.TrackTripletMatch

/-! The two observed residues. A common delay translates both
by the same amount. No upper bound is needed on their gap. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
set_option Elab.async false

def left (lit : Bool) := if lit then 4 else 1
def right (lit : Bool) := if lit then 0 else 6

def hits (lit : Bool) (d : Nat) (f : Nat → Prop) :=
  ∃a b,TrackChime.adjacent f a b ∧ a%7=(d+left lit)%7 ∧ b%7=(d+right lit)%7

theorem prepared (d : Nat) (f : Nat → Prop) (h : d%7=0) :
    hits false d f ↔ ∃a b,TrackChime.adjacent f a b ∧ a%7=1 ∧ b%7=6 := by
  unfold hits
  rw [show (d+left false)%7=1 by change (d+1)%7=1;omega,
    show (d+right false)%7=6 by change (d+6)%7=6;omega]

theorem literal (d : Nat) (f : Nat → Prop) (h : d%7=0) :
    hits true d f ↔ ∃a b,TrackChime.adjacent f a b ∧ a%7=4 ∧ b%7=0 := by
  unfold hits
  rw [show (d+left true)%7=4 by change (d+4)%7=4;omega,
    show (d+right true)%7=0 by change (d+0)%7=0;omega]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
