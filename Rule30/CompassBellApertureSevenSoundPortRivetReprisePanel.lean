import Rule30.CompassBellApertureSevenSoundPortRivetReprise
import Rule30.CompassQueueFlareFocusPath
import Rule30.WatchHeadCanalWitness

/-! Install one Reprise phase on both inputs. The incoming launch
address and strobe count are layout parameters, independent of
which row is installed. Every later strobe still carries the
raw table, even after a stationary alarm has been reported. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)
open Latch (train translate move power form)
open Ruler (frame)
open Fast (Clock)

structure Panel where
  prog : CTS.Program
  j : Nat
  z : Nat
  u : Nat
  n : Nat

namespace Panel
variable (s : Panel)

def data := Fast.raw s.prog
def top := train s.data
def age (w : Word) := shift s.top s.j s.z+Queue.launch 0 w
def time := s.top.period*s.u
def stop := Pin.site s.time s.n
def pin := s.stop-↑s.time
def root := s.pin-s.top.ray (s.j+1)
def source (w : Word) := translate s.root (s.top.phase (s.age w))
def row (w : Word) := Pin.install s.time s.n (s.source w)

theorem ready (w : Word) : Pin.Prepared (s.row w) s.time s.n := Pin.installed _ _ _

theorem preserved (w : Word) (i : Int) (l : s.pin≤i) : s.row w i=s.source w i :=
  Pin.above _ _ _ 0 (Nat.zero_le _) _ (by unfold pin stop at l;omega)

theorem high (w : Word) (m : Nat) (i : Int) (l : s.pin≤i) :
    frame (s.row w) (s.top.period*m) i=s.top.phase (s.age w+m) (i-s.root) := by
  rw [Ruler.same (s.preserved w) _ _ l,source,frame,Latch.move,translate,
    s.top.phase_add,frame,show i+↑(s.top.period*m)-s.root=i-s.root+↑(s.top.period*m) by omega]

theorem range : s.pin<s.root := by
  have a := (s.top.bounds (s.j+1)).1
  unfold root HeadContact.Train.ray
  rw [show s.top.site=0 by rfl]
  omega

theorem intact (w : Word) (m : Nat) (i : Int) (l : s.root≤i) :
    frame (s.row w) (s.top.period*m) i=translate s.root (Latch.seed s.data) i := by
  rw [s.high _ _ _ (Int.le_trans (Int.le_of_lt s.range) l),
      s.top.reset _ _ (by change 0≤i-s.root;omega)]
  rfl

theorem start (w : Word) (i : Int) (l : s.root≤i) :
    s.row w i=translate s.root (Latch.seed s.data) i := by
  have h := s.intact w 0 i l
  rwa [Nat.mul_zero,Ruler.origin] at h

def back := 533*↑(s.n+1:Nat)-(205:Int)

theorem quiet (w : Word) : Lower (s.row w) s.back 0 := by
  have a := (s.ready w).initial.west.west.west.west.west
  rw [show 533*↑(s.n+1:Nat)-(41:Int)-41-41-41-41=s.back by unfold back;omega] at a
  exact a.phase (by decide)

def clock (w : Word) : Clock where
  x := s.row w
  d := s.root
  P := s.top.period
  E := Queue.launch 0 w
  B := fun j => witness s.back s.root (s.top.period*2^j)
  H := by
    intro i hi
    have a := s.intact w 1 i hi
    rwa [Nat.mul_one,←s.start w i hi] at a
  L := by
    intro j
    rw [top,Latch.power,←Nat.pow_add]
    exact (s.quiet w).changed s.root _

theorem loaded (w : Word) : (s.clock w).Loaded s.prog := by
  change (s.clock w).table s.data.length (s.row w)=s.data
  apply List.ext_getElem
  · simp [Clock.table]
  intro i hi hj
  simp only [Clock.table,List.getElem_ofFn]
  rw [show (s.clock w).d=s.root by rfl,show (s.clock w).P=(train s.data).period by rfl,
    Ruler.same (s.start w) _ _ (by omega),frame,Latch.move,translate,
    show s.root+1+↑i+↑((train s.data).period-1:Nat)-s.root=
      ↑i+1+↑((train s.data).period-1:Nat) by omega,
    ←frame,Latch.retrieve _ _ (by omega),form,HeadSplit.header,if_neg (by omega),
    if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

theorem changed (w : Word) :
    Rightmost ((s.clock w).row (2^(s.j+1))) (s.row w) s.pin := by
  have a := Pilot.displacement s.top (s.j+1) (s.age w)
  have q := s.high w 0
  rw [Nat.mul_zero,Ruler.origin,Nat.add_zero] at q
  change Rightmost (frame (s.row w) (s.top.period*2^(s.j+1))) (s.row w) s.pin
  constructor
  · rw [s.high _ _ _ (Int.le_refl _),q _ (Int.le_refl _),
      show s.pin-s.root=s.top.ray (s.j+1) by unfold root;omega]
    exact a.1
  intro i hi
  rw [s.high _ _ _ (by omega),q _ (by omega)]
  exact a.2 _ (by unfold root;omega)

theorem focus (w : Word) : (s.clock w).tap (s.j+1)=s.pin :=
  ((s.clock w).change _).unique (s.changed w)

end Panel
end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
