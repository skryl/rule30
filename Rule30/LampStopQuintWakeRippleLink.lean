import Rule30.LampStopQuintWakeRippleMath
import Rule30.LampStopQuintWakeMeetJoin

/-!
A physical link from a generated low digit to the operand tape.
A fixed projection plate copies that digit into the repeating
full-adder interface. The whole western suffix depends only on
the distance and the subsequent ordinary operands.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple.Link
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

def start : Int := -2155
def base := Meet.target (Meet.plate 10)
def beam (t k : Nat) : Bool := run base t (start-1440+↑k+↑t)
def feed (t : Nat) := (beam t 0).toNat+2*(beam t 1).toNat

def launcher (w : List Digit) : Row := fun j =>
  if j<start-1440 then under feed start 1440 (slide (-900) (tape w)) j else base j

def connect (x : Row) (m : Nat) (w : List Digit) : Row :=
  Meet.plan x (Meet.date (m+38)) (launcher w)

def meeting (x : Row) (m : Nat) (w : List Digit) : Row :=
  run (connect x m w) (Meet.date (m+38))

def plain (x : Row) (m : Nat) : Row :=
  run (Meet.install m (Meet.plate 10) x) (Meet.date (m+38))

def source (x : Row) (m : Nat) : Row :=
  slide 480 (run (Meet.install m (Meet.plate 10) x) (Meet.finish m))

variable {x : Row} {m : Nat} {i : Index} {b : Bool} {t : Nat} {j : Int}

theorem left (h : Meet.Generated x m b i) (y : Row) (a : j<5) :
    run (Meet.plan x (Meet.date (m+38)) y) (Meet.date (m+38)) j=y j := by
  let r := Meet.date (m+38)
  have q (u : Nat) (l : u<r) :
      Strip (frame (Meet.plan x r y) u) (5-↑r) 2 (Meet.drive r u) := by
    intro k e
    rw [frame,Meet.front (by omega),
      show 5-↑r+↑k+(↑u:Int)=↑u-↑r+5+↑k by omega]
    have z := h.history l e
    change run x u (↑u-↑r+5+↑k)=Meet.edge r u k at z
    rw [z,Meet.drive]
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
    exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _
  have e := realized (t:=0) (j:=5) (d:=r) (x:=Meet.plan x r y)
    (c:=Meet.drive r) (y:=y) (fun _ l => if_pos l) (fun k l => by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact q k l) j a
  rwa [Nat.zero_add] at e

theorem aligned (h : Meet.Generated x m b i) (w : List Digit)
    (l : start-1440≤j) : meeting x m w j=plain x m j := by
  unfold meeting connect plain Meet.install Meet.load
  by_cases a : j<5
  · rw [left h _ a,left h _ a,launcher,if_neg (by omega),base]
  rw [Meet.front (by omega),Meet.front (by omega)]

theorem corridor (h : Meet.Generated x m b i) (w : List Digit)
    (l : start-1440+↑t≤j) : run (meeting x m w) t j=run (plain x m) t j := by
  apply light_cone
  intro z a _
  exact aligned h _ (by omega)

theorem boundary (h : Meet.Generated x m b i) (w : List Digit) (l : t<1440) :
    Strip (frame (meeting x m w) t) (start-1440) 2 (feed t) := by
  have q : ∀z<5,plain x m z=base z := by
    intro z u
    exact left h base u
  intro k u
  rw [frame,corridor h _ (by omega),sameWest 5 q _ _ (by unfold start;omega),feed]
  change beam t k=_
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

private theorem lifted {c : Bool} (a : Pair x (-480) (Meet.first 10 b) (Meet.second 10 b c)) :
    Pair (slide 480 x) 0 true c := by
  have z : ∀a d,Meet.second 10 a d=d := by decide +kernel
  rw [z] at a
  have d : Pair x (-480) true c := a
  exact movedPair 480 d

theorem copy (h : Meet.Generated x m b i) :
    Pair (source x m) 0 true (lo i) := by
  unfold source
  exact lifted (h.next 10)

theorem time (m : Nat) : Meet.finish m=Meet.date (m+38)+1440 := by
  unfold Meet.finish Meet.duration
  rw [Meet.time]
  omega

theorem handoff (h : Meet.Generated x m b i) (w : List Digit) :
    run (connect x m w) (Meet.finish m)=slide (-480) (load (source x m) w) := by
  rw [time,run_add]
  funext z
  change run (meeting x m w) 1440 z=_
  rw [slide,show z- -480=z+480 by omega]
  by_cases a : z<start
  · rw [west _ _ _ (by unfold start at a;omega)]
    have q := realized (t:=0) (j:=start) (d:=1440) (x:=meeting x m w)
      (c:=feed) (y:=slide (-900) (tape w)) (by
        intro u l
        rw [run,meeting,connect,left h _ (by unfold start at l;omega),launcher,if_pos (by omega)])
      (fun k l => by rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact boundary h w l) z a
    rwa [Nat.zero_add,slide,show z- -900=z+480+420 by omega] at q
  rw [east _ _ _ (by unfold start at a;omega),corridor h _ (by omega),
    source,slide,show z+480-480=z by omega,time,run_add,plain]

theorem finish (h : Meet.Generated x m b i) (w : List Digit) :
    Pair (run (connect x m w) (Meet.finish m+Ripple.time w))
      (-↑(distance w)-480) true (carry (lo i) w) := by
  rw [run_add,handoff h,moved]
  exact movedPair (-480) (Ripple.finish (copy h) w)

theorem read (h : Meet.Generated x m b i) (u : List Digit) (p : Digit) (w : List Digit) :
    run (connect x m (u++p::w)) (Meet.finish m+(Ripple.time u+1352))
      (-860-↑(distance u))=sum (carry (lo i) u) p := by
  rw [run_add,handoff h,moved,slide,
    show -860-↑(distance u)- -480= -380-↑(distance u) by omega]
  exact Ripple.read (copy h) u p w

end Rule30.LampStop.Quint.Wake.Ripple.Link
