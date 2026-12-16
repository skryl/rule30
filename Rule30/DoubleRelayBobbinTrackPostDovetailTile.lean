import Rule30.DoubleRelayBobbinTrackPostReaderOrder
import Rule30.DoubleRelayBobbinTrackPostRecord

/-! A finite western tape can be used with every eastern input. A common fresh pulse one cell beyond the protected part witnesses every required moving-clock change. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

structure Service (α : Type) where
  source : CTS.Program
  payload : α → Word
  east : α → Row
  period : α → Nat
  positive : ∀a,0<period a
  returns : ∀a,∀i≥(38:Int),Ruler.frame (east a) (period a) i=east a i
  ongoing : ∀a,Reader.Live source (payload a)
  rank : Nat → Nat
  high : ∀n,n≤rank n
  visit : Nat → α
  fair : ∀a k,∃n,k≤n ∧ visit n=a

structure Tile where
  stop : Nat
  supply : Row

namespace Tile
variable (t : Tile) (east : Row)

def edge := -885-(t.stop:Int)

def cord : Row := fun i =>
  if 38≤i then east i else if i<t.edge then false else if i=t.edge then true else t.supply i

theorem west {x y : Row} {i : Int} (l : i<38) : t.cord x i=t.cord y i := by
  simp only [cord,if_neg (show ¬38≤i by omega)]

theorem header (i : Int) (l : 38≤i) : t.cord east i=east i := if_pos l

theorem inside (i : Int) (l : t.edge<i) (r : i<38) : t.cord east i=t.supply i := by
  rw [cord,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem marker : Center.Edge (t.cord east) t.edge := by
  constructor
  · rw [cord,if_neg (by unfold edge;omega),if_neg (by omega),if_pos rfl]
  intro i h
  rw [cord,if_neg (by unfold edge at h;omega),if_pos h]

theorem fresh {k : Nat} (l : 0<k) :
    Ruler.frame (t.cord east) k (t.edge-2*↑k)≠t.cord east (t.edge-2*↑k) := by
  have a := t.marker east
  rw [Ruler.frame,show t.edge-2*↑k+↑k=t.edge-↑k by omega,(a.after k).1,a.2 _ (by omega)]
  decide

def rawClock (P : Nat) (hp : 0<P)
    (ret : ∀i≥(38:Int),Ruler.frame east P i=east i) : Clock where
  x := t.cord east
  d := 38
  P := P
  E := 0
  B j := 923+t.stop+2*(P*2^j)
  H i l := (Ruler.same (t.header east) P i l).trans ((ret i l).trans (t.header east i l).symm)
  L j := by
    have q := t.fresh east (Nat.mul_pos hp (Nat.two_pow_pos j))
    rw [show (38:Int)-↑(923+t.stop+2*(P*2^j):Nat)=t.edge-2*↑(P*2^j:Nat) by unfold edge;omega]
    exact q

def clock {α : Type} (s : Service α) (a : α) :=
  t.rawClock (s.east a) (s.period a) (s.positive a) (s.returns a)

theorem lower {α : Type} (s : Service α) (a : α) (j : Nat) :
    t.edge-2*↑(s.period a*2^j:Nat)≤(t.clock s a).tap j := by
  let c := t.clock s a
  have h : c.distance j≤923+t.stop+2*(s.period a*2^j) :=
    (Odometer.first_spec (c.delta j) (c.B j)).1
  change _≤(38:Int)-↑(c.distance j)
  unfold edge
  omega

end Tile

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
