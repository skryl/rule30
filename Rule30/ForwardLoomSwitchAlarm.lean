import Rule30.ForwardLoomSwitchCoast

/-! The empty portion after the last operation keeps the stationary
detector clear throughout the programming strip. The same western
command then tests the returned state, with no external sampling. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)

def coast (l : Nat) := 206*l
def base (w : Tape) := front (coast w.length) w
def duration (l : Nat) := 78*l+26*coast l
def planted (w : Tape) (x : Row) :=
  Toggle.join (load (coast w.length) w x) (duration w.length)

variable {x : Row} {b : State} {w : Tape}

theorem ready (h : Packet x (base w) b) :
    Packet (run (load (coast w.length) w x) (duration w.length)) 0 (w.foldl act b) := by
  have q : Packet (run (load (coast w.length) w x) (78*w.length)) (coast w.length)
      (w.foldl act b) := finish h
  rw [show coast w.length=2*(103*w.length) by dsimp [coast];omega] at q
  have p := q.walk.1
  rw [duration,run_add,show 26*coast w.length=52*(103*w.length) by dsimp [coast];omega]
  rw [show coast w.length=2*(103*w.length) by dsimp [coast];omega]
  exact p

theorem before (h : Packet x (base w) b) (s : Nat) (hs : s<duration w.length) :
    Toggle.Clear (run (load (coast w.length) w x) s) (duration w.length-s) := by
  intro i hi
  have q : Packet (run (load (coast w.length) w x) (78*w.length)) (coast w.length)
      (w.foldl act b) := finish h
  by_cases e : s<78*w.length
  · have p := q.1
    rw [show 78*w.length=s+(78*w.length-s) by omega,run_add] at p
    rw [Back.past p i (by dsimp [atSite,site,coast];omega),Toggle.plain]
    apply same
    dsimp [duration,coast,atSite,site]
    omega
  rw [show coast w.length=2*(103*w.length) by dsimp [coast];omega] at q
  have y := q.walk.2 (s-78*w.length) (by dsimp [duration,coast] at hs;omega)
  rw [←run_add,show 78*w.length+(s-78*w.length)=s by omega,
    show 52*(103*w.length)-(s-78*w.length)=duration w.length-s by dsimp [duration,coast];omega] at y
  rw [show coast w.length=2*(103*w.length) by dsimp [coast];omega]
  exact y i hi

theorem result (h : Packet x (base w) b) :
    (w.foldl act b=.first → first (planted w x) (duration w.length+16)) ∧
    (w.foldl act b≠.first → ¬rings (planted w x)) := by
  have a := (ready h).receive
  have p := before h
  constructor
  · intro e
    apply first.shift _ (Toggle.deliver p).2
    rw [(Toggle.deliver p).1]
    exact a.1 e
  exact fun e => Toggle.delivered p (a.2 e)

theorem detector (h : Packet x (base w) b) :
    Prefix.alarm.eventually (planted w x) ↔ w.foldl act b=.first := by
  rw [Prefix.hears]
  have p := result h
  by_cases e : w.foldl act b=.first
  · exact iff_of_true (p.1 e).rings e
  exact iff_of_false (p.2 e) e

theorem current (u v : Tape) (h : Packet x (base (u++v)) b) :
    let i := atSite (front (coast (u++v).length) v)
    let y := run (planted (u++v) x) (78*u.length)
    y (i+4)=decide (u.foldl act b=.first) ∧ y (i+2)=decide (u.foldl act b=.third) := by
  obtain ⟨y,p,q⟩ := process (w:=v) (n:=coast (u++v).length) u h
  dsimp only
  rw [planted,Toggle.above _ _ _ _ (by simp only [Toggle.ray,duration,atSite,site,front,List.length_append];omega),
    Toggle.above _ _ _ _ (by simp only [Toggle.ray,duration,atSite,site,front,List.length_append];omega),q,
    load,fuse,if_neg (by omega),fuse,if_neg (by omega)]
  exact p.tag

end Rule30.ForwardLoom.Switch
