import Rule30.WatchHeadSirenWall
import Rule30.CompassQueueSplice

/-! The full period-155 installation, recentered on the Queue rays.
No upper data is needed to calculate a disagreement bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Station (host view splice)

def reference (x : Row) (offset : Int) : Row := fun j => x (offset+j)

theorem encoded {e : Encoding} (wall : e.left=Watched.Control.wall) (w : Word) (d : Int) :
    Tail (reference (e.row w) d) (e.start w-1-d) := by
  intro i
  rw [reference,Encoding.row,if_pos (by omega),wall,Watched.Control.wall_read,
    show (e.start w-(d+(e.start w-1-d-↑i))-1).toNat=i by omega]

def support (p : Program) (k n : Nat) :=
  host p id (fun _ => (panel p).tap k) (fun _ => n)

def offset (p : Program) (k n : Nat) := Station.start n-(panel p).tap k

theorem physical (p : Program) (w : Word) (k n : Nat) :
    (support p k n).row w=splice p w ((panel p).tap k) n := by
  rw [support,Station.prepared];rfl

theorem recentered (p : Program) (w : Word) (k n : Nat) :
    reference ((support p k n).row w) (offset p k n)=view p w k n := by
  rw [physical]
  rfl

def cut (p : Program) (w : Word) (k n : Nat) :=
  (support p k n).start w-1-offset p k n

theorem tail (p : Program) (w : Word) (k n : Nat) :
    Tail (view p w k n) (cut p w k n) := by
  rw [←recentered]
  exact encoded (e:=support p k n) rfl w _

def bits (p : Program) := (data p).length+2-3+1+4

theorem power (p : Program) : (panel p).P=2^(bits p) := by
  change Tally.period (data p).length*2^4=_
  rw [Tally.period,HeadBoundary.power,bits,Nat.pow_add,Nat.pow_succ _ ((data p).length+2-3),Nat.mul_comm 2]

theorem double (p : Program) (j : Nat) : (panel p).P*2^j=2^(bits p+j) := by
  rw [power,Nat.pow_add]

def bound (p : Program) (w : Word) (k n j : Nat) :=
  witness (cut p w k n) ((panel p).tap k) ((panel p).P*2^j)

theorem live (p : Program) (w : Word) (k n j : Nat) :
    let r := (panel p).tap k-↑(bound p w k n j)
    frame (view p w k n) ((panel p).P*2^j) r ≠ view p w k n r := by
  dsimp only [bound]
  rw [double]
  exact (tail p w k n).changed _ _

def line (p : Program) (w : Word) (k n : Nat) : Splice :=
  ⟨view p w k n,panel p,launch 0 w,k,Station.opened p w k n,bound p w k n,live p w k n⟩

structure Mount (p : Program) (w : Word) where
  x : Row
  d : Int
  b : Int
  k : Nat
  tail : Tail (reference x d) b
  cover : ∀ i≥(panel p).tap k, x (d+i)=install p 0 w i

namespace Mount
variable {p : Program} {w : Word} (m : Mount p w)

def deck : Splice where
  u := reference m.x m.d
  q := panel p
  E := launch 0 w
  k := m.k
  h := m.cover
  B j := witness m.b ((panel p).tap m.k) ((panel p).P*2^j)
  L j := by
    rw [double]
    exact m.tail.changed _ _

theorem running (t : Nat) (i : Int) :
    frame m.deck.u t i=run m.x t (m.d+i+↑t) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Int.natCast_zero,Int.add_zero,run];rfl
  | succ t ih =>
    rw [frame,run,Rule30.step]
    have a (j : Int) := ih (j-↑t)
    simp only [frame,Int.sub_add_cancel] at a
    rw [a,a,a,run,Rule30.step]
    congr 2 <;> omega

theorem strobe (n : Nat) (i : Int) :
    m.deck.row n i=run m.x ((panel p).P*n) (m.d+i+↑((panel p).P*n)) :=
  m.running _ _

end Mount

def station (p : Program) (w : Word) (k n : Nat) : Mount p w where
  x := (support p k n).row w
  d := offset p k n
  b := cut p w k n
  k := k
  tail := encoded (e:=support p k n) rfl w _
  cover := by
    rw [physical]
    exact Station.opened p w k n

theorem placed (p : Program) (w : Word) (k n : Nat) :
    (station p w k n).x=splice p w ((panel p).tap k) n :=
  physical p w k n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
