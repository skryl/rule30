import Rule30.CompassQueueFlareDockPacket

/-! One common contact site for all inputs of the same length
at the same source index. The source duration is an independent
setup parameter. It may be different on the two branches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
open Fast (Clock)
open Pulse (Word)
open Plan (Target)
open Focus.Path (seed state elapsed live)
open Couple (period maximum)
open Focus (station sense)
open Prefix (alarm)

variable (p : Target)
def dest (d k : Nat) := station (maximum p d k)
def pin (d k : Nat) := Key.tap (dest p d k)
def flight (d k : Nat) := 3+26*(dest p d k+2)

variable (w : Word) (k n : Nat)
def gap := dest p w.length k-station (period p*n)
def board := extra (Focus.Path.start p.prog w k n) (gap p w k n)
def clock := translate (offset (gap p w k n)) (Focus.Path.reader p.prog w k n)

def code (f g : Word → Nat) := shift (Focus.Path.code p.prog f g)
  (fun u => gap p u (f u) (g u))

theorem placed (f g : Word → Nat) :
    (code p f g).row w=board p w (f w) (g w) := by
  rw [code,encoded,Focus.Path.encoded]
  rfl

theorem installed : (clock p w k n).x=board p w k n := rfl
theorem raw : (clock p w k n).Loaded p.prog :=
  loaded _ _ (Focus.Path.loaded ..)
theorem initial : (clock p w k n).E=launch 0 w := rfl
theorem rate : (clock p w k n).P=period p := rfl

theorem start : Key.begins (board p w k n) :=
  begins _ (Focus.Path.wall p.prog w k n) _

variable {p : Target} {w : Word} {k n : Nat}

theorem size (e : elapsed p.prog w k=n) :
    station (period p*n)+gap p w k n=dest p w.length k := by
  have a : period p*n≤maximum p w.length k := by
    rw [←e]
    exact Couple.bounded p w k k (Nat.le_refl _)
  unfold gap dest station
  omega

theorem physical (e : elapsed p.prog w k=n) :
    (clock p w k n).tap (3*k+1)+↑(period p*n)=pin p w.length k := by
  have a := size (p:=p) e
  rw [clock,tap,Int.add_right_comm,show period p*n=Focus.Path.duration p.prog n from rfl,Focus.Path.position,pin,←a]
  change Key.tap (station (period p*n))+offset (gap p w k n)=_
  unfold Key.tap Key.address Flare.gate offset
  omega

theorem entry (e : elapsed p.prog w k=n) :
    Key.Open (run (board p w k n) (period p*n)) (dest p w.length k)
      (sense (seed p.prog) (3*k)) := by
  rw [←size (p:=p) e]
  exact opening ..

theorem event (e : elapsed p.prog w k=n) (t : Nat) :
    Key.event (run (board p w k n) t) ↔ t=period p*n := by
  constructor
  · rintro ⟨j,b,h⟩
    exact (Key.unique (start ..) h (entry e)).1
  rintro rfl
  exact ⟨_,_,entry e⟩

theorem guarded (e : elapsed p.prog w k=n) (t : Nat) (l : t≤period p*n) :
    ¬alarm.fires (run (board p w k n) t) := by
  rw [Prefix.fires]
  exact (Key.clear (start ..) (entry e) l).1

theorem arrival (a : live p.prog w k) (e : elapsed p.prog w k=n) :
    run (board p w k n) (period p*n)=packet (seed p.prog) (3*k) (dest p w.length k)
      (flag (state p.prog w k).tape) := by
  have h := (Focus.Path.reaches a).2
  rw [e] at h
  rw [←size (p:=p) e]
  exact entire _ _ _ _ _ _ h

theorem signal (a : live p.prog w k) (e : elapsed p.prog w k=n) :
    run (board p w k n) (period p*n) (pin p w.length k)=sense (seed p.prog) (3*k)
      ↔ (state p.prog w k).tape.head?=some true := by
  rw [arrival a e,pin,value,flag,decide_eq_true_eq]

theorem hears (a : live p.prog w k) (e : elapsed p.prog w k=n) :
    alarm.eventually (board p w k n) ↔ (state p.prog w k).tape.head?=some true := by
  rw [Prefix.hears,Key.exact (start ..) (entry e)]
  exact signal a e

theorem sent (a : live p.prog w k) (e : elapsed p.prog w k=n)
    (h : (state p.prog w k).tape.head?=some true) :
    first (board p w k n) (period p*n+flight p w.length k) := by
  rw [flight,←Nat.add_assoc]
  exact Key.sent (start ..) (entry e) ((signal a e).mpr h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
