import Rule30.DoubleRelayTwiceBand

/-! A binary loading word can be used twice. One tick after the first
subtraction the second borrow is applied to exactly the bit just written.
A controlled replacement of that bit still leaves the rest of the tape
intact and produces the corresponding pair of outgoing borrows. -/

namespace Rule30.Two.Feedback.Five.Twice
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Control Routing.Op OutPort.Reuse Ruler

def view (x : Row) : Row := fun i => x (i-19)
def front (x : Row) := frame (view x) 3
def read (x : Row) := x (-1)
def middle (x : Row) := front x 18
def closed (x : Row) := frame (view x) 4 18
def change (x : Row) (u : Bool) := put (front x) 18 u
def after (x : Row) (u : Bool) := frame (change x u) 10

theorem viewTime (x : Row) : frame (view x) 13=Recurrent.frame x 1 := by
  funext i
  unfold frame view Recurrent.frame
  rw [Recurrent.translate]
  congr 1;omega

theorem actual (x : Row) : after x (middle x)=Recurrent.frame x 1 := by
  rw [after,change,middle,putSelf,front,←Ruler.add]
  exact viewTime x

theorem origin (x : Row) (t : Nat) : frame (view x) t 18=run x t (t-1) := by
  unfold frame view
  rw [Recurrent.translate]
  congr 1;omega

variable {x y : Row} {d q c : Bool}

private theorem joinLow {a : Band} {n : Nat}
    (l : Packet.Has x (-19) 19 n) (r : a.Has x 0) :
    (Band.mk (19+a.width) (Plan.Packed.join 1 19 n a.word)).Has (view x) 0 := by
  have z := l.append (pack r)
  intro i hi
  rw [view,show (0+↑i-19:Int)= -19+↑i by omega]
  exact (z i hi).symm

theorem openBit (v : Held x (Dense.load (head d::[]) y) (flags q c)) :
    read x=d ∧ (written d q c).Has (front x) 0 ∧ LeftEq (Recurrent.frame x 1) y := by
  obtain ⟨a,b⟩ := readied (Dense.shielded (safe d).1) v.base
  have t : Packet.Has x (-19) 19 (head d) := a
  have r : (Band.mk 8 (packet (flags q c))).Has x 0 := fun i hi => (v.data i hi).symm
  refine ⟨(t 18 (by decide)).symm.trans (atThree d q c).1,triple (joinLow t r),?_⟩
  intro i hi
  have h := b i hi
  change run x 13 (i+13-19)=_ at h
  rw [show i+13-19=i-6 by omega] at h;exact h

private theorem points {a : Band} {v u : Bool} (h : a.Has x 0)
    (k : a.Shows 18 u ∧ a.Shows 19 false ∧ a.Shows 20 v ∧ 20≤a.width) :
    x 18=u ∧ x 19=false ∧ x 20=v :=
  ⟨h.showBit k.1,h.showBit k.2.1,h.showBit k.2.2.1⟩

theorem levels (h : (written d q c).Has (front x) 0) :
    middle x=(d ^^ q) ∧ front x 19=false ∧ front x 20=c := by
  exact points h (atThree d q c).2

theorem gate (h : (written d q c).Has (front x) 0) (u : Bool) :
    frame (change x u) 1 18=(u ^^ c) := by
  have e : change x u 18=u := rfl
  have f : change x u 19=false := (levels h).2.1
  have g : change x u 20=c := (levels h).2.2
  change localRule (change x u 18) (change x u 19) (change x u 20)=_
  rw [e,f,g];rfl

theorem naturalGate (h : (written d q c).Has (front x) 0) :
    closed x=(middle x ^^ c) := by
  have a := gate h (middle x)
  rw [change,middle,putSelf] at a
  rw [closed,show 4=3+1 from rfl,Ruler.add]
  exact a

private theorem coast (h : (written d q c).Has (front x) 0) (u : Bool) :
    LeftEq (after x u) (Recurrent.frame x 1) := by
  have r : (forced d q c u).Has (change x u) 0 := OutPort.Reuse.patched h 18 u
  have p := (pack r).after (m:=2) 9 (border d q c u).1
  have s := p.replace (m:=2) (by decide) (border d q c u).2
  have t := (pack h).after (m:=2) 9 (atThree d q c).2.2.2.2
  have equal (i : Int) (l : i<2) : frame (change x u) 9 i=frame (front x) 9 i := by
    by_cases m : i<0
    · apply light_cone
      intro j _ hj
      rw [change,put,if_neg (by omega)]
    have b := (s i.toNat (by omega)).symm.trans (t i.toNat (by omega))
    rw [show (0:Int)+↑(9:Nat)+↑i.toNat=i+↑(9:Nat) by omega] at b
    exact b
  have j : Recurrent.frame x 1=frame (front x) 10 := by
    rw [←viewTime,front,←Ruler.add]
  intro i hi
  rw [after,j,show 10=9+1 from rfl,Ruler.add,Ruler.add]
  apply light_cone
  intro k _ hk
  exact equal k (by omega)

theorem relay (v : Held x (Dense.load [head d,tail d] y) (flags q c)) (u : Bool) :
    Held (Recurrent.frame (after x u) 1) y (dest d q c u) := by
  obtain ⟨_,h,t⟩ := openBit (d:=d) (q:=q) (c:=c) (y:=Dense.load [tail d] y) v
  obtain ⟨a,b,r,k,_⟩ := check d q c u
  have l : (forced d q c u).Has (change x u) 0 := OutPort.Reuse.patched h 18 u
  have f := scanSound l (leftPath d q c u)
  rw [a] at f
  have w := (coast h u).trans t
  obtain ⟨i,j⟩ := readied (Dense.shielded (safe d).2) w
  have g : (prepend d (half d q c u)).Has (view (after x u)) 0 :=
    joinLow (show Packet.Has (after x u) (-19) 19 (tail d) from i) f
  have z := scanSound g (rightPath d q c u)
  rw [b,viewTime] at z
  refine ⟨?_,(pack z).replace r k⟩
  intro m hm
  have s := j m hm
  change run (after x u) 13 (m+13-19)=_ at s
  rw [show m+13-19=m-6 by omega] at s;exact s

end Rule30.Two.Feedback.Five.Twice
