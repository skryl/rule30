import Rule30.CompassBellApertureSevenSoundPortRivetLedgerTap

/-! Literal word packets and the data-dependent positions of the
single-cell reads. All times in this module refer to one orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

def due (m k : Nat) := 77+714*m+17*k
def origin (n m k : Nat) := Pin.site (due m k) n-↑(due m k)
def launch (n m k : Nat) := origin n m k+828*↑m
def time (u : Data) := 683+714*u.length+17*u.count true
def site (j : Int) (u : Data) := j-828*↑u.length-705+↑(time u)

variable {x : Row} {j : Int} {m n k : Nat} {u v w : Data} {d : Bool}

theorem phase (w : Data) : Pace.offset (Pace.path w)%17=0 := by
  have z := Pace.complete (Pace.path w)
  rw [Pace.duration] at z
  omega

theorem readout (h : Installed x j (Pace.path w)) (t : Nat)
    (l : t<due w.length (w.count true)) :
    Edge (frame x t) (j-828*↑w.length) t := by
  have a := approach h t (by rw [Pace.duration];unfold due at l;omega)
  rw [Pace.length,show j-↑(828*w.length:Nat)=j-828*↑w.length by omega] at a
  exact a.period (by have := phase w;omega)

theorem fall (h : Installed x j (Pace.path w)) :
    frame x (due w.length (w.count true)) (j-828*↑w.length)=false := by
  have a := departure h.wake
  rw [←Ruler.add,Pace.duration,Pace.length,
    show j-↑(828*w.length:Nat)=j-828*↑w.length by omega,
    show 68+(714*w.length+17*w.count true+9)=due w.length (w.count true) by unfold due;omega] at a
  exact a

theorem bit (h : Installed x j (Pace.path w)) (k : Nat) (l : k≤w.count true) :
    frame x (due w.length k) (j-828*↑w.length)=decide (k<w.count true) := by
  by_cases a : k=w.count true
  · rw [a,decide_eq_false (by omega)];exact fall h
  rw [decide_eq_true (by omega)]
  exact (readout h _ (by unfold due;omega)).leftBit (by unfold due;omega)

theorem parts (u v : Data) : Pace.path (u++v)=Pace.path u++Pace.path v := by
  induction u with
  | nil => rfl
  | cons d u ih => rw [List.cons_append,Pace.path,ih,Pace.path,List.append_assoc]

theorem visit (h : Installed x j (Pace.path (u++d::v))) :
    Hot (frame x (68+Pace.ticks (Pace.path u))) (j-↑(Pace.width (Pace.path u)))
      (Pace.packet d++Pace.path v) := by
  rw [parts] at h
  exact h.travel

theorem sample (h : Installed x j (Pace.path (u++d::v))) :
    run x (time u) (site j u)=d := by
  have a := tap (visit h)
  rw [←Ruler.add,Pace.duration,Pace.length,frame] at a
  simpa only [site,time,
    show 68+(714*u.length+17*u.count true)+615=683+714*u.length+17*u.count true by omega,
    show j-↑(828*u.length:Nat)=j-828*↑u.length by omega] using a

theorem actual (h : Installed x j (Pace.path (u++true::v))) :
    At (run x (time u)) (site j u-21) (long::Pace.path v) := by
  have a := highTap (visit h)
  rw [←Ruler.add,Pace.duration,Pace.length,
    show 68+(714*u.length+17*u.count true)+615=time u by unfold time;omega] at a
  have g := physical a
  rwa [show j-↑(828*u.length:Nat)-726+↑(time u)=site j u-21 by unfold site;omega] at g

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
