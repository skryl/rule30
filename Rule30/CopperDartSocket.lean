import Rule30.CopperDartClock
import Rule30.CopperFixed

/-! A right-bounded upper continuation admits a finite installation before
any chosen command time. Normalize the receiver at the origin. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
structure Socket where
  c : Ray
  bound : Int
  stop : ∀i>bound,c.x i=false
  pos : 0≤bound
  time : Nat
  links : Nat
  safe : time+2*c.period<links

namespace Socket
variable (s : Socket) (a b : Bool)

def g := distance s.c a
def base := port (s.g a)-41*↑s.links
def upper := 0-s.base a
def lower := s.upper a-↑(s.g a)
def contact := s.time+flight (s.g a)
def alarm := s.contact a+(latency (s.g a)+129*s.links)
def board := Copper.place (plate s.c a b) (s.base a)
def seed := Edge.rewind (s.board a b) (s.bound-s.base a) s.time

theorem positive : 0<s.g a := (range s.c a).1

theorem before : s.contact a<s.links := by
  have z : s.g a≤4*s.c.period := (range s.c a).2
  unfold contact flight;have := s.safe;omega

theorem bounded (i : Int) (l : s.bound-s.base a<i) : s.board a b i=false := by
  have p : 0<s.base a+i := by have := s.pos;omega
  rw [board,Copper.place,same _ _ _ _ (by omega),lane,if_pos p,s.stop _ (by omega)]

theorem installed : run (s.seed a b) s.time=s.board a b :=
  (Edge.restored (s.bounded a b) s.time).1

theorem support (i : Int) (l : s.bound-s.base a-↑s.time<i) : s.seed a b i=false :=
  (Edge.restored (s.bounded a b) s.time).2 0 (Nat.zero_le _) i (by omega)

theorem after (t : Nat) (i : Int) :
    run (s.seed a b) (s.time+t) i=run (plate s.c a b) t (s.base a+i) := by
  rw [run_add,s.installed,board,Copper.translate]

theorem pins :
    run (s.seed a b) s.time (s.upper a)=a ∧ run (s.seed a b) s.time (s.lower a)=(!b) := by
  obtain ⟨h,g,_⟩ := band s.c a b
  rw [s.installed,board,Copper.place,Copper.place,lower,upper,show s.base a+(0-s.base a)=0 by omega,
    show s.base a+(0-s.base a-↑(s.g a))=0-↑(distance s.c a) by unfold Socket.g;omega]
  exact ⟨h,g⟩

theorem mounted :
    Ready (run (s.seed a b) (s.contact a)) (41*↑s.links) (s.g a) a b := by
  obtain ⟨u,h,f,z⟩ := ready s.c a b
  have atSite (j : Int) :
      run (s.seed a b) (s.contact a) (41*↑s.links+j)=
        run (plate s.c a b) (flight (s.g a)) (port (s.g a)+j) := by
    rw [contact,s.after,base,show port (s.g a)-41*↑s.links+(41*↑s.links+j)=port (s.g a)+j by omega]
  refine ⟨?_,(atSite _).trans h,(atSite _).trans f,?_⟩
  · intro i l
    have m : s.base a+i<port (s.g a)+west (s.g a) := by unfold base;omega
    have w : run (plate s.c a b) (flight (s.g a)) (s.base a+i)=
        lay (port (s.g a)) 2 (stock (s.g a)) (s.base a+i) := u _ m
    rw [contact,s.after,w]
    unfold lay base
    split <;> split <;> first | omega | congr 2 <;> omega
  intro i l m
  rw [contact,s.after]
  change 41*↑s.links+west (s.g a)<i at l
  change i<41*↑s.links+east (s.g a) at m
  have r : ∀ j, port (s.g a)+west (s.g a)<j → j<port (s.g a)+east (s.g a) →
      run (plate s.c a b) (flight (s.g a)) j=false := z
  exact r _ (by unfold base;omega) (by unfold base;omega)

end Socket

end Rule30.Copper.Dart
