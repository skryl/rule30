import Rule30.CopperDartSignal

/-! Diagnostic histories keep every tick of the installation. Reassign one
rank at departure and the second at collision, including simultaneous contact. -/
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
namespace Socket
variable (s : Socket) (a b u v : Bool)

def takeoff := put (s.board a b) (s.upper a) u
def nearing := run (s.takeoff a b u) (flight (s.g a))
def project := put (s.nearing a b u) (s.lower a+↑(flight (s.g a))) (!v)
def trial (t : Nat) :=
  if t<s.time then run (s.seed a b) t else
  if t<s.contact a then run (s.takeoff a b u) (t-s.time) else
  run (s.project a b u v) (t-s.contact a)

theorem regular : s.trial a b a b=run (s.seed a b) := by
  have z : s.takeoff a b a=s.board a b := by
    funext i
    rw [takeoff,put];split
    · subst i;rw [←s.installed];exact (s.pins a b).1.symm
    rfl
  have w : s.project a b a b=run (s.seed a b) (s.contact a) := by
    funext i
    have j : s.lower a+↑(flight (s.g a))=41*↑s.links+west (s.g a) := by
      have h := (placement (s.positive a)).2;unfold lower upper base;omega
    rw [project,j,put,nearing,z,←s.installed,←run_add,←contact]
    split
    · subst i;exact (s.mounted a b).2.2.1.symm
    rfl
  funext t
  rw [trial,z,w,←s.installed,←run_add,←run_add]
  split
  · rfl
  split <;> rw [Nat.add_sub_of_le (by omega)]

theorem departureAt : s.takeoff a b u=Copper.place (launch s.c a b u) (s.base a) := by
  funext i
  rw [takeoff,board,Copper.place,put,launch,put]
  change (if i=s.upper a then u else plate s.c a b (s.base a+i))=_
  simp only [show i=s.upper a ↔ s.base a+i=0 by unfold upper;omega]

theorem changed : s.project a b u v=Copper.place (amend s.c a b u v) (s.base a) := by
  funext i
  rw [project,put,nearing,s.departureAt,Copper.translate,Copper.place,amend,put]
  have h := (placement (s.positive a)).2
  have j : i=s.lower a+↑(flight (s.g a)) ↔ s.base a+i=port (s.g a)+west (s.g a) := by
    unfold lower upper;omega
  unfold g at j
  simp only [j,g,arrive]

theorem redirect : Ready (s.project a b u v) (41*↑s.links) (s.g a) u v := by
  rw [s.changed]
  obtain ⟨z,j,k,w⟩ := redirected s.c a b u v
  have e (t : Int) : s.base a+(41*↑s.links+t)=port (s.g a)+t := by unfold base;omega
  dsimp only [Ready,Band,Copper.place]
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    have m : s.base a+i<port (s.g a)+west (s.g a) := by unfold base;omega
    have f : amend s.c a b u v (s.base a+i)=lay (port (s.g a)) 2 (stock (s.g a)) (s.base a+i) :=
      z _ m
    rw [f];unfold lay base
    split <;> split <;> first | omega | congr 2 <;> omega
  · rw [e];exact j
  · rw [e];exact k
  intro i l m
  apply w
  · change port (s.g a)+west (s.g a)<s.base a+i;unfold base;omega
  change s.base a+i<port (s.g a)+east (s.g a);unfold base;omega

end Socket

end Rule30.Copper.Dart
