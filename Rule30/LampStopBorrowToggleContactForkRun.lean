import Rule30.LampStopBorrowToggleContactForkClock

/-!
The moving sign arrives at absolute site 7. The only preparation
is west of the arrival cone and independent of the sign, the
five literals and the eastern controller. Every earlier tick misses
the stationary program detector.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact.Fork
open HiddenTile (Strip)
open HiddenTile.Restart (ladder under realized Past)
set_option Elab.async false
set_option maxHeartbeats 7400000
set_option maxRecDepth 12000

open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Ruler (frame)

def drive (T t : Nat) := pair (T-t)
def mount (x y : Row) (k : Nat) : Row := fun i=>
  let T := Duet.Fork.date k
  if i<7-↑T then under (drive T) 7 T (launch y) i else x i

theorem same (x y : Row) (k : Nat) (i : Int) (l : 7-↑(Duet.Fork.date k)≤i) :
    mount x y k i=x i := if_neg (by omega)

variable {x : Row} {k : Nat} {v : Bool}

theorem visible (x y : Row) (k t : Nat) (i : Int)
    (l : 7-↑(Duet.Fork.date k)+↑t≤i) : run (mount x y k) t i=run x t i := by
  have p := Ruler.same (same x y k) t (i-↑t) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at p

theorem applied (h : Driven x (Duet.Fork.date k)) (y : Row) :
    Driven (mount x y k) (Duet.Fork.date k) := by
  intro r b g i a
  rw [visible _ _ _ _ _ (by omega)]
  exact h _ b g i a

theorem west (h : Driven x (Duet.Fork.date k)) (y : Row) :
    ∀i,i<7 → run (mount x y k) (Duet.Fork.date k) i=launch y i := by
  intro i l
  have p := realized (x:=mount x y k) (y:=launch y) (t:=0) (j:=7)
    (d:=Duet.Fork.date k) (c:=drive (Duet.Fork.date k))
    (fun i u=>by simp only [run,mount,if_pos u]) (by
      intro r a m b
      rw [frame,Nat.zero_add,drive,Int.natCast_zero,Int.sub_zero,
        show (7:Int)-↑(Duet.Fork.date k)+↑m+↑r=7-↑(Duet.Fork.date k-r:Nat)+↑m by omega]
      have g := applied h y (Duet.Fork.date k-r) (by omega) (by omega) m b
      rwa [show Duet.Fork.date k-(Duet.Fork.date k-r)=r by omega] at g) i l
  rwa [Nat.zero_add] at p

theorem silence (e : Center.Edge x (rim k)) (h : Driven x (Duet.Fork.date k))
    (y : Row) (t : Nat) (l : t<Duet.Fork.date k) : ¬Probe.detector.fires (run (mount x y k) t) := by
  by_cases a : t+18≤Duet.Fork.date k
  · intro b
    have z := (Probe.fires _).mp b 25
    change run (mount x y k) t (-11)=true at z
    rw [visible _ _ _ _ _ (by omega),(e.after t).2 _ (by unfold rim;omega)] at z
    contradiction
  have q := short (applied h y) (west h y) (r:=Duet.Fork.date k-t) (by omega)
    (by omega) (by omega)
  rwa [show Duet.Fork.date k-(Duet.Fork.date k-t)=t by omega] at q

theorem land (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) (y : Row) :
    Landed (mount x y k) y (Duet.Fork.rotate v k) (Duet.Fork.date k) := by
  have p := common e h
  exact ⟨silence e p y,west p y,(visible _ _ _ _ _ (by omega)).trans (delivered h)⟩

theorem fixedWest (x : Row) (w : List Write.Op) (k : Nat) :
    Past (mount x (program w) k) (-411-1152*↑w.length-4*↑(Duet.Fork.date k)) := by
  intro i l
  simp only [mount,if_pos (show i<7-↑(Duet.Fork.date k) by omega)]
  exact (finite_west w).underneath (j:=7) (by omega) (drive (Duet.Fork.date k)) _ i l

end Rule30.LampStop.Borrow.Toggle.Contact.Fork
