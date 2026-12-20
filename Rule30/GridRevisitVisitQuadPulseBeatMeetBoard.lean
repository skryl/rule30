import Rule30.GridRevisitVisitQuadPulseBeatMeetRemain

/-!
Load independent natural numbers h and j as a finite change between common periodic exteriors. Every 96 ticks h counts down and j grows. Their live nonzero and parity cells meet at the cut. The larger count keeps growing indefinitely after that encounter.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet
open Ruler (frame)
open Three (East western)
open Nest (inner growing)

def gap (h : Nat) := 8*(h/9+1)
def width (h : Nat) := port (gap h)
def seed (h : Nat) := 9-h%9
def load (h j : Nat) := Nest.Splice.load (inner (seed h)) (width h) j
def reading (h j k : Nat) := frame (load h j) (96*k)

variable {h j k : Nat}

theorem space (h : Nat) : 2≤width h := by unfold width port;omega

theorem front (h j : Nat) : Remain (load h j) (width h) h := by
  have f : Front (runFrom false) (width h) (8*(seed h+h)) true := by
    have l : 0<gap h := by unfold gap;omega
    rw [width,show gap h=(gap h-1)+1 by omega,
      show 8*(seed h+h)=9*(gap h-1+1) by unfold seed gap;omega]
    exact beyond _
  have a : Remain (inner (seed h)) (width h) h :=
    Remain.advance (k:=seed h) f.2.1
  intro t l
  rw [←a t l,trit,trit,load,
    Nest.Splice.front (growing _).1 _ _ _ _ (by omega),
    Nest.Splice.front (growing _).1 _ _ _ _ (by omega)]

theorem back (h j : Nat) : drop (western (load h j)) (width h)=western (inner j) := by
  rw [load,Nest.Splice.load,(installed _).2,Rec.tail]

theorem outer (h j k : Nat) :
    Active (reading h j k) (width h+port (j+k)) (j+k) false :=
  Nest.Splice.outer _ _ _ _

theorem exterior (h j : Nat) :
    East (load h j) 4 ∧
    ∀r,western (load h j) (width h+port j+r)=Wake.stock r ∧
       western (load h j) (width h+port j+r+152)=Wake.stock r :=
  Nest.Splice.exterior _ _ _

theorem countdown (l : k≤h) (j : Nat) :
    Remain (reading h j k) (width h) (h-k) ∧
    drop (western (reading h j k)) (width h)=western (inner (j+k)) := by
  have a : Remain (load h j) (width h) (k+(h-k)) := by
    rw [Nat.add_sub_of_le l];exact front _ _
  refine ⟨a.advance,?_⟩
  rw [reading,a.drive (exterior h j).1 (space h) (growing j).1 (back h j),
    inner,inner,←Ruler.add,←Nat.mul_add]

theorem core (j : Nat) : Core (inner j) (alt false j) :=
  (panel_ok false Wake.stock).1.visit j

theorem live (l : k≤h) (j : Nat) :
    Holds (western (reading h j k)) (width h) (alt false (j+k)) := by
  intro r lr
  exact (congrFun (countdown l j).2 r).trans (by simpa only [Nat.zero_add] using (core (j+k)).2 r lr)

theorem meet (l : k≤h) (j : Nat) :
    Contact (frame (reading h j k) 39) (width h) (decide (k<h)) (alt false (j+k)) := by
  rw [show (decide (k<h))=decide (0<h-k) by simp;omega]
  exact sense (outer h j k).1 (space h) (countdown l j).1.input (live l j)

theorem gate (l : k≤h) (j : Nat) :
    western (frame (load h j) (96*k+40)) (width h+30)=
      (decide (k<h) && ((j+k)%2==1)) := by
  rw [show 96*k+40=96*k+(39+1) by omega,Ruler.add,Ruler.add]
  simpa only [alt,Bool.false_xor] using (meet l j).output

end Quad.Pulse.Beat.Toggle.Meet

end Rule30.Grid.Revisit.Visit
