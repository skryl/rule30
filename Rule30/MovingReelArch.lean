import Rule30.MovingReelRail

/-! A physical trip from one fixed register to the far end of a
programmed line and back. Every intermediate station is addressed
in the original laboratory coordinates. -/
namespace Rule30.MovingReel
open CyclicScan ForwardLoom.Braid Two.Feedback Two.Feedback.Control
open HiddenTile
open Routing.Op (LeftEq Pins preserve)

def radius (p : List Bool) := 112+6*p.length
def farTime (p : List Bool) := period+60*p.length
def duration (p : List Bool) := period+70*p.length

def crossing (p : List Bool) (y : Row) :=
  Shuttle.flight (radius p) (settle.load (railTape p y))

def away (p : List Bool) (y : Row) :=
  Shuttle.Dual.rise.load (Holly.load spins (crossing p y))

def archTrack (f : Twin.Update) (p : List Bool) (y : Row) :=
  Dense.load (Shuttle.Dual.device (table f)).tape (Shuttle.socket (away p y))

def arch (f : Twin.Update) (p : List Bool) (y : Row) := collect (archTrack f p y)

def returning (f : Twin.Update) (p : List Bool) (s : Register) :=
  coming p (s.advance f)

structure Arch (x y : Row) (f : Twin.Update) (p : List Bool) (s : Register) : Prop where
  base : LeftEq x (arch f p y)
  data : s.placed x

variable {p q : List Bool} {x y z : Row} {s r : Register} {f : Twin.Update} {n : Nat}

theorem away.same (p : List Bool) (h : Pins x n y) :
    Pins (away p x) (13013+70*p.length+n) (away p y) := by
  have a := Shuttle.flightSame (radius p) (preserve settle.safe (railTape.same p h))
  have c : Pins (Holly.load spins (crossing p x))
      (38+(Shuttle.advance (radius p)+(15+(16*p.length+n)))) (Holly.load spins (crossing p y)) := by
    intro i u q
    apply Holly.Home.loadSame _ q
    intro j r t
    change i+19*↑(2:Nat)≤j at r
    exact a _ (by
      change -((Shuttle.advance (radius p)+(15+(16*p.length+n)):Nat):Int)≤j
      omega) t
  have u := preserve Shuttle.Dual.riseSafe c
  rw [show Shuttle.Dual.rise.width=30 by rfl,
    show 30+(38+(Shuttle.advance (radius p)+(15+(16*p.length+n))))=13013+70*p.length+n by
      unfold Shuttle.advance radius;omega] at u
  exact u

theorem arch.same (f : Twin.Update) (p : List Bool) (h : Pins x n y) :
    Pins (arch f p x) (duration p+n) (arch f p y) := by
  have g := preserve (device.safe false) (preserve promote.safe
    (Dense.pins (Shuttle.Dual.device (table f)).safe (Shuttle.socketSame (away.same p h))))
  rw [Shuttle.Dual.cost,show promote.width=23 by rfl,show (device false).width=22 by rfl,
    show 22+(23+(19*10+(22+(13013+70*p.length+n))))=duration p+n by
      unfold duration period;omega] at g
  exact g

theorem Arch.result (h : Arch x y f p s) :
    run x 14 (-6)=s.answer ∧
    Shuttle.Dual.Written (Twin.after x 172 (-85)) (away p y) (table f s.tally) := by
  obtain ⟨a,b⟩ := Register.collect (y:=archTrack f p y) h.data h.base
  have c := Shuttle.Dual.finish (f:=table f) (z:=s.tally)
    (y:=Shuttle.socket (away p y)) b
  have d := Shuttle.Dual.write (z:=table f s.tally) (y:=away p y) c
  rw [Twin.combine,Twin.combine] at d
  exact ⟨a,d⟩

theorem Arch.send (h : Arch x y f p s) :
    Holly.Held (Twin.after x 216 (-109)) (crossing p y) (departure (f s.tally)) := by
  let w := Twin.after x 172 (-85)
  have a := Shuttle.Dual.Written.start (y:=Holly.load spins (crossing p y))
      (x:=w) (z:=table f s.tally) h.result.2
  have b := Holly.Held.step (a:=spins) (y:=crossing p y) a
  have e : Recurrent.frame (Twin.after w 18 (-12)) (Holly.cost spins)=
      Twin.after (Twin.after w 18 (-12)) 26 (-12) := by
    funext i
    rw [Recurrent.frame,Twin.after,Twin.after,view,show Holly.cost spins=2 by rfl]
    congr 1 <;> omega
  rw [e,Twin.combine] at b
  unfold w at b
  rw [Twin.combine] at b
  exact b

theorem Arch.out (h : Arch x y f p s) :
    Inbound (run x (farTime p)) y p (s.advance f) := by
  have a := Shuttle.fly (d:=radius p) (y:=settle.load (railTape p y)) h.send
  have b := settle.land (z:=f s.tally) (y:=railTape p y) a
  rw [Twin.combine,Twin.combine,
    show 216+(Shuttle.travel (radius p)+12)=farTime p by
      unfold farTime period Shuttle.travel Shuttle.span radius;omega,
    show (-109:Int)+(↑(radius p)+ -3)=atRail p by unfold atRail radius;omega] at b
  exact ⟨b.1,b.2,datum.ok _⟩

theorem Arch.along (q : List Bool) (g : Arch x y f (q++p) s) :
    Inbound (run x (farTime (q++p)+10*q.length)) y p (coming q (s.advance f)) := by
  rw [run_add];exact Inbound.along q g.out

theorem Arch.returns (h : Arch x y f p s) :
    LeftEq (run x (duration p)) y ∧ (returning f p s).placed (run x (duration p)) := by
  have z := h.out.endpoints
  rwa [←run_add,show farTime p+10*p.length=duration p by unfold farTime duration;omega] at z

end Rule30.MovingReel
