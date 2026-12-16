import Rule30.DoubleRelayBobbinTrackLatchOrderSparseResult

/-! Duplicate a Walker sample using the next return of exactly the
same tap. This is a second actual reading of the same orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur (heads)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
open Sparse (W Gain)
set_option Elab.async false
variable {P v : Word} {H : Prop} {a b c j : Nat}

def offset (p : CTS.Program) (i : Nat) := 4*unit p (i/2)*(i%2)
def clock (p : CTS.Program) (w : Word) (i : Nat) :=
  TrackClock.strobes p w (i/2)+offset p i
def absolute (p : CTS.Program) (w : Word) (i : Nat) :=
  TrackOrigin.dates p w (i/2)+2^(w.length+1)*offset p i

theorem repeat_tap (q : Queue.Panel) (w : Word) (j m t : Nat) :
    Ruler.frame (q.deck 0 w) (q.P*t + 4*(q.P*2^(3*j))*m) (q.tap (3*j+1))=
    Ruler.frame (q.deck 0 w) (q.P*t) (q.tap (3*j+1)) := by
  have e : q.P*t+4*(q.P*2^(3*j))*m=q.P*(t+2^(3*j+1)*(2*m)) := by
    rw [Nat.mul_add,Nat.pow_succ,←Nat.mul_assoc (2^(3*j)*2),Nat.mul_assoc (2^(3*j)) 2 2,
      ←Nat.mul_assoc q.P,←Nat.mul_assoc q.P,Nat.mul_comm (q.P*2^(3*j))]
  rw [e,←Queue.Panel.after,←Queue.Panel.after,Queue.Panel.deck,q.clock,q.clock,←Nat.add_assoc,q.stride]
  simp

theorem raw (p : CTS.Program) (w : Word) (i : Nat) (h : line p w (i/2)≠[]) :
    Ruler.frame ((Queue.code p).row w) (clock p w i) ((Queue.panel p).tap (3*(i/2)+1)) =
      heads p w (i/2) := by
  rw [←ForwardLoom.Spur.Walker.true_bit p w _ h]
  rw [ForwardLoom.Spur.Walker.cell]
  unfold clock TrackClock.strobes ForwardLoom.Spur.Walker.site ForwardLoom.Spur.Walker.time
  rw [Queue.encoded,Queue.install]
  exact repeat_tap _ _ _ _ _

theorem scaled (p : CTS.Program) (w : Word) (i : Nat) (h : line p w (i/2)≠[]) :
    absolute p w i=TrackOrigin.age p w+2^(w.length+1)*clock p w i := by
  rw [absolute,TrackOrigin.date h,clock,Nat.mul_add,Nat.add_assoc]

theorem literal (p : CTS.Program) (w : Word) (i : Nat) (h : line p w (i/2)≠[]) :
    Ruler.frame ((TrackOrigin.literal p).row w) (absolute p w i)
      ((TrackOrigin.board p w).tap (3*(i/2)+1))=heads p w (i/2) := by
  have t := TrackOrigin.genuine h
  unfold TrackOrigin.site at t
  rw [TrackOrigin.identified] at t
  have e : Ruler.frame ((TrackOrigin.literal p).row w) (TrackOrigin.dates p w (i/2))
      ((TrackOrigin.board p w).tap (3*(i/2)+1))=heads p w (i/2) := by
    unfold Ruler.frame TrackOrigin.dates at *
    rw [Int.natCast_add,Int.add_comm (↑(TrackOrigin.age p w)),←Int.add_assoc]
    exact t
  rw [←e,absolute,TrackOrigin.dates,Nat.add_assoc,Ruler.add,
      Ruler.add _ (TrackOrigin.age p w) (TrackOrigin.pulse p w.length (TrackOrigin.source p w) (i/2)),
      TrackOrigin.forward]
  unfold TrackOrigin.pulse TrackOrigin.source
  rw [TrackOrigin.identified]
  generalize _ + Queue.skip _ _ = t
  rw [TrackOrigin.installed,offset,unit,←Nat.mul_assoc (2^(w.length+1)),
      Nat.mul_left_comm (2^(w.length+1)) 4,←Nat.mul_assoc (2^(w.length+1)),←TrackOrigin.scale]
  exact repeat_tap _ _ _ _ _

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
