import Rule30.CouplerArchiveSocket

/-! Generate each possible record from the same eastern seed.
The earlier eastern data of every command are preserved exactly. -/
namespace Rule30.Coupler.Archive.Socket
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open QueueVeto.FuseLine (First pulse)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

def count (n : Nat) := 5+2*n
def span (n : Nat) := 26*count n
def loc (n : Nat) := position (count n)
def total (n t : Nat) := span n+(t+52)

def warm (x p : Row) (n : Nat) :=
  repair (view x (loc n)) (span n) (-1) (mount p (frame x n))

theorem started (x p : Row) (n : Nat) :
    run (warm x p n) (span n)=mount p (frame x n) ∧
      ∀t≤span n,∀j : Int,(-1:Int)-↑(span n)+↑t<j →
        run (warm x p n) t j=run x t (loc n+j) := by
  have e : ∀j> (-1:Int),mount p (frame x n) j=run (view x (loc n)) (span n) j := by
    intro j l
    rw [mount,if_neg (by omega),view_run,view]
    rfl
  have q := Quick.Seven.Library.Steer.Back.restore e
  exact ⟨q.1,fun t l j h=>by rw [warm,q.2 t l j h,view_run,view]⟩

theorem earlier (x p : Row) (l : k≤count n) (g : 0≤i) :
    run (warm x p n) (26*k) (position k-loc n+i)=station x k i := by
  rw [(started x p n).2 (26*k) (by unfold span;omega) _
    (by unfold loc span position;omega),station,view]
  congr 1
  omega

theorem preserved (x p : Row) (n : Nat) (i : Int) (l : 0≤i) :
    warm x p n i=x (loc n+i) :=
  (started x p n).2 0 (by omega) i (by omega)

theorem blank (p : Row) (n : Nat) (l : 50≤loc n+i) :
    warm (Triple.start a b c) p n i=false := by
  rw [preserved _ _ _ i (by unfold loc position at l;omega)]
  exact Triple.blank (Drive.field Triple.loop) a b c _ l

theorem continuous (h : Shared z (frame x n) t) (l : u≤t) (g : -1≤i) :
    run (warm x (reader z t) n) (span n+u) i=run (frame x n) u i := by
  rw [run_add,(started ..).1,openEast h l (by omega)]

theorem measured (h : Shared z (frame x n) t) :
    Dock (warm x (reader z t) n) (total n t) (TraceAt x n (-1) t) := by
  rw [Dock,total,run_add,(started ..).1]
  exact sent h

end Rule30.Coupler.Archive.Socket
