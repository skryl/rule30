import Rule30.DoubleRelayBobbinTrackPostRailPacket
import Rule30.DoubleRelayBobbinTrackLatchDuoEastWireOrder

/-! On the literal padded Duo source a high retry sits on a copy
of an earlier leading edge. The exact usable width depends on just
one tap, irrespective of the rest of the queue. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Latch (Emitter)
open Latch.Duo (samples)
open Latch.Duo.East (gate row stepSize)
open Latch.Duo.East.Blank (active early lag launch width anchor)
set_option Elab.async false
set_option maxHeartbeats 650000

variable {P v : Word} {i : Nat} {H : Prop}

theorem dates (h : Emitter P v H) (i d n : Nat) :
    ∃r m,3*i+2+Latch.Duo.East.Blank.width P v i d≤r ∧
      launch P v i d n=travel (gate P v) (active i (samples P v true i)) r m := by
  let w := Latch.Duo.East.Blank.width P v i d
  obtain ⟨b,f⟩ := Latch.Duo.East.Blank.age h i w n
  have p : 0<b := by
    by_cases l : b=0
    · rw [l,Nat.mul_zero,Nat.add_zero,(Latch.Duo.East.Blank.portion h i).2] at f
      have y := (Latch.Duo.East.Blank.portion h i).1
      have a := Nat.mul_pos (Nat.two_pow_pos (3*i+2))
        (show 0<Latch.Duo.East.Blank.amount P v i by omega)
      omega
    omega
  obtain ⟨m,e⟩ := Gray.boundary (b-1)
  rw [Nat.sub_add_cancel p] at e
  refine ⟨3*i+2+w+Gray.index (b-1),m,Nat.le_add_right ..,?_⟩
  rw [launch,Latch.Duo.East.Blank.instant,Latch.Duo.East.returned,f,atTime,
    clock,Nat.pow_add 2 (3*i+2+w),Nat.mul_assoc (2^_),←e]

theorem deep (d : Nat) {r : Nat} (l : 3*i+2+Latch.Duo.East.Blank.width P v i d≤r) :
    (gate P v).tap r<firstAt (gate P v) (active i (samples P v true i)) := by
  let w := Latch.Duo.East.Blank.width P v i d
  have a := Latch.Duo.East.Blank.tap_gap P v i w
  have b : (gate P v).tap r≤(gate P v).tap (3*i+2+w) := by
    rcases Nat.eq_or_lt_of_le l with g|g
    · rw [g];exact Int.le_refl _
    exact Int.le_of_lt ((gate P v).decreasing g)
  have c := Latch.Duo.East.Blank.phase P v i
  rw [Latch.Duo.East.tap] at a
  change (gate P v).tap r<0-2*↑(early P v i)
  unfold w Latch.Duo.East.Blank.width lag at b a
  split at c <;> omega

theorem slot (h : Emitter P v H) (d n : Nat) (hi : samples P v true i=true) :
    ∃r m,launch P v i d n=early P v i+span (gate P v) r*(2*m+1) ∧
      (∀j,Clear (run (row P v) (launch P v i d n)) (anchor P v i d n) j ↔
        2*↑(early P v i+j:Nat)< -(gate P v).tap r) ∧
      (∀j,Packet (run (row P v) (launch P v i d n)) (anchor P v i d n) j ↔
        2*↑(early P v i+j:Nat)+1< -(gate P v).tap r) ∧
      ∀j,Clear (run (row P v) (launch P v i d n)) (anchor P v i d n) j →
        ↑(span (gate P v) r*(2*m):Nat)<anchor P v i d n-↑j := by
  obtain ⟨r,m,l,e⟩ := dates h i d n
  have z := deep d l
  have a : anchor P v i d n=front (gate P v) (active i (samples P v true i)) r m := by
    have q := Latch.Duo.East.Blank.phase P v i
    rw [hi,if_pos rfl] at q
    rw [anchor,lag,front,firstAt,←e,show (gate P v).e.site=0 from rfl]
    change _=(0:Int)-2*↑(early P v i)+_
    omega
  have head : row P v=(gate P v).e.seed := by rw [row,TrackOrigin.literalRow];rfl
  refine ⟨r,m,e,?_,?_,?_⟩
  · intro j
    rw [head,e,a,corridor _ z,show (gate P v).e.site=0 from rfl,Int.zero_sub]
    rfl
  · intro j
    have w := Latch.Duo.East.Blank.anchor_word h i d n
    rw [hi,head,e,a] at w
    rw [head,e,a,Rail.exact _ z m j w,show (gate P v).e.site=0 from rfl,Int.zero_sub]
    rfl
  intro j p
  rw [head,e,a] at p
  rw [a]
  have f := limit (gate P v) z m j p
  rw [show (gate P v).e.site=0 from rfl,Int.zero_add] at f
  exact f

theorem positive (h : Emitter P v H) (d n j : Nat) (hi : samples P v true i=true)
    (p : Clear (run (row P v) (launch P v i d n)) (anchor P v i d n) j) :
    0<anchor P v i d n-↑j := by
  obtain ⟨_,_,_,_,_,f⟩ := slot h d n hi
  have := f j p;omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
