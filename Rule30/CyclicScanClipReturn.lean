import Rule30.CyclicScanClipEdit

/-! Return a pair on exactly the original cells after the one-hot writing contact, including trajectories with one physical assignment. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

open Shuttle
open Two.Feedback Two.Feedback.Control

/-- Move nine cells farther east than the ordinary Dual return.
This compensates exactly for the displacement of the contact. -/
def wire (y : Row) := Dual.rise.load (flight 104 (Dual.land.load y))
def action (live : Bool) : Update :=
  if live then store else fun z => (z.1 ^^ (!z.2),!z.2)

def start := Five.Device.keys [0,0]
def endKeys (live : Bool) := Five.Device.keys (if live then [3,4,2] else [2,2,3])
def relay (live : Bool) := start.seq (endKeys live)
def tail (live : Bool) (y : Row) :=
  Twin.enter.load (Dense.load (relay live).tape (Shuttle.socket (wire y)))

variable {x y : Row} {n : Nat} {z : Bits} {live : Bool}

theorem size (live : Bool) : (relay live).tape.length=10 := by cases live <;> rfl

theorem code : ∀live a b : Bool,
    (relay live).action (Twin.take (a,b))=Dual.tag (action live (a,b)) := by decide +kernel

theorem finish (h : Five.Held x (Dense.load (relay live).tape y) (Twin.take z)) :
    Five.Held (after x 130 (-60)) y (Dual.tag (action live z)) := by
  have g := (relay live).run h
  rw [size,code live z.1 z.2] at g
  have e : Recurrent.frame x 10=after x 130 (-60) := by
    funext i
    rw [Recurrent.frame,after,view]
    congr 1 <;> omega
  rwa [e] at g

theorem tailSame (live : Bool) (h : Pins x n y) :
    Pins (tail live x) (13146+n) (tail live y) := by
  have a := Routing.Op.preserve Twin.enterSafe (Dense.pins (relay live).safe
    (socketSame (Routing.Op.preserve Dual.riseSafe
      (flightSame 104 (Routing.Op.preserve Dual.landSafe h)))))
  rw [size,show Twin.enter.width=25 by rfl,show Dual.rise.width=30 by rfl,
    show Dual.land.width=21 by rfl,show 25+(19*10+(22+(30+(Shuttle.advance 104+(21+n)))))=13146+n
      by unfold Shuttle.advance;omega] at a
  exact a

theorem displays (h : Twin.Station x (tail live y) z) :
    Dual.Written (Dual.hit x) (wire y) (action live z) := by
  have t := Twin.gather (y:=Dense.load (relay live).tape (Shuttle.socket (wire y))) h.1 h.2
  have v := Dual.write (z:=action live z) (y:=wire y) (finish (live:=live) (z:=z) t)
  rw [Twin.combine,Twin.combine] at v
  exact v

theorem lands (h : Twin.Station x (tail live y) z) :
    Twin.Station (after x 13155 9) y (action live z) := by
  have t := Dual.Written.start (y:=flight 104 (Dual.land.load y)) (displays h)
  have v := Dual.recover (z:=action live z) (fly (d:=104) t)
  rw [Dual.hit,Twin.combine,Twin.combine,Twin.combine] at v
  exact v

def period := 13172
def resume (x : Row) (u : Bool) := run (assign x u) 13162

theorem position (x : Row) (t : Nat) :
    after (after x t (-9)) 13155 9=run x (t+13155) := by
  rw [Twin.combine]
  funext i
  rw [after,view]
  congr 1
  omega

theorem stationary (h : Twin.Station (commit x) (tail live y) z) :
    Twin.Station (run x period) y (action live z) := by
  have g := lands h
  rw [commit,position] at g
  exact g

theorem resumed {u : Bool} (h : Twin.Station (deliver x u) (tail live y) z) :
    Twin.Station (resume x u) y (action live z) := by
  have g := lands h
  rw [deliver,position] at g
  exact g

end Rule30.CyclicScan.Clip
