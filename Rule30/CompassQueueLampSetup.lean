import Rule30.CompassQueueLampEvent
import Rule30.CompassQueueRegister

/-! Mount the fixed-site reader at an arbitrary Queue tap. Exactly
the upper half beginning at that tap is kept. The lower initial
half is prepared by inversion for the selected capture strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Ruler (frame)
open Quad.Glider.Courier (rewind rewind_low rewind_high tick)
open Quad.Glider.Lamp (hops handover low left fixed flash seen)
open CTS (Program)

def place (x : Row) (s : Int) : Row := fun i => x (i-s)

theorem moved (x : Row) (s : Int) (t : Nat) (i : Int) :
    frame (place x s) t i=frame x t (i-s) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,place]
  | succ t ih =>
    rw [Ruler.add,Ruler.add x,tick,tick,ih,ih,ih,
      show i+1-s=i-s+1 by omega,show i+2-s=i-s+2 by omega]

def count (d : Nat) := hops (d+8)
def ray (d : Nat) := cell (count d)-↑d
def offset (q : Panel) (k u : Nat) := ray (q.P*u)-q.tap k
def source (q : Panel) (E k u : Nat) := place (q.stream E) (offset q k u)
def mount (q : Panel) (E k u : Nat) : Row :=
  let d := q.P*u
  rewind (source q E k u) (place (shield (count d)) (-↑d)) (ray d) d

variable (q : Panel) (E k u : Nat)

theorem upper (i : Int) (h : q.tap k≤i) :
    mount q E k u (i+offset q k u)=q.stream E i := by
  unfold mount
  rw [rewind_high _ _ _ _ _ (by unfold offset;omega),source,place,Int.add_sub_cancel]

theorem armed : Armed (mount q E k u) (q.P*u) (count (q.P*u)) := by
  constructor
  · intro i hi
    let d := q.P*u
    change i<cell (count d) at hi
    have e := rewind_low (source q E k u) (place (shield (count d)) (-↑d)) (ray d) d
      (i-↑d) (by unfold ray;omega)
    rw [frame,Int.sub_add_cancel,place,show i-↑d-(-↑d)=i by omega] at e
    exact e
  unfold count hops handover
  omega

theorem preserved (n : Nat) (i : Int) (a : q.tap k≤i) :
    frame (mount q E k u) (q.P*n) (i+offset q k u)=q.stream (E+n) i := by
  have g : ∀ l≥ray (q.P*u),mount q E k u l=source q E k u l :=
    rewind_high _ _ _ _
  rw [Ruler.same g _ _ (by unfold offset;omega),source,moved,Int.add_sub_cancel]
  exact congrFun (q.clock E n) i

theorem capture :
    run (mount q E k u) (q.P*u) (cell (count (q.P*u)))=q.stream (E+u) (q.tap k) := by
  have h := preserved q E k u u _ (Int.le_refl _)
  rw [frame,show q.tap k+offset q k u+↑(q.P*u)=cell (count (q.P*u)) by
    unfold offset ray;omega] at h
  exact h

theorem reports (t : Nat) :
    flash (mount q E k u) t ↔
      arrival (q.P*u) (count (q.P*u))≤t ∧
      (t-arrival (q.P*u) (count (q.P*u)))%17=1 ∧ q.stream (E+u) (q.tap k)=true := by
  rw [(armed q E k u).heard,capture]

theorem detects : seen (mount q E k u) ↔ q.stream (E+u) (q.tap k)=true := by
  rw [(armed q E k u).detects,capture]

theorem settled (i : Int) (h : i≤low (q.P*u+8)) : mount q E k u i=left i := by
  have z := (armed q E k u).landed
  rw [show q.P*u+36=handover (q.P*u+8) by unfold handover;omega] at z
  exact fixed z _ h

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
