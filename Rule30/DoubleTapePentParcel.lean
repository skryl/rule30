import Rule30.DoubleTapePentTempoRun
import Rule30.TwoFiveLatchRotation

/-!
Twelve raw Barrington literals share one stationary return of cost 38.
The final zero to eleven literals of a stage use cost 35. The only
commands added to each block are fixed rotations independent of the
literal values. Each literal is visible on its own physical pin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Two.Feedback
open Five (Device)
open Recurrent (frame frame_zero frame_add)
set_option Elab.async false

def width (n : Nat) := if n=12 then 38 else 35
def rotate (t : Nat) : Device :=
  let a := (42-t)%5
  (Device.keys (List.replicate a 3)).seq (Five.Latch.Once.rest (t-2*a))
def finish (n : Nat) := rotate (width n-3*n)
def body : List Bool → Device → Device
  | [],d => d
  | b::w,d => (Device.ask b).seq (body w d)
def block (w : List Bool) : Loop := ⟨body w (finish w.length)⟩

theorem rotations (n : Fin 13) (s : Five.State) :
    3*n.val+(finish n.val).cost=width n.val ∧
    decode ((finish n.val).action s)=label s := by decide +revert +kernel

theorem length (w : List Bool) (d : Device) : (body w d).cost=3*w.length+d.cost := by
  induction w with
  | nil => rw [body,List.length_nil,Nat.mul_zero,Nat.zero_add]
  | cons b w ih =>
    rw [body,Device.cost_seq,ih,List.length_cons,show (Device.ask b).cost=3 by rfl]
    omega

theorem execute (w : List Bool) (d : Device) (s : Five.State) :
    (body w d).action s=d.action (Five.eval w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => rw [body,Device.apply_seq,ih];rfl

variable {w : List Bool} {x y : Row} {s : State} {d : Device} {i : Nat}

theorem cost (l : w.length≤12) : (block w).device.cost=width w.length := by
  rw [block,length]
  exact (rotations ⟨w.length,by omega⟩ 0).1

theorem next (l : w.length≤12) (s : State) :
    (block w).next s=label (Five.eval w (label s)) := by
  rw [Loop.next,block,execute]
  exact (rotations ⟨w.length,by omega⟩ _).2

theorem period (l : w.length≤12) :
    (block w).period=if w.length=12 then 8610 else 8391 := by
  rw [Loop.period,cost l,width]
  split <;> rfl

theorem exposed_pin (h : (body w d).Live x y s) (l : i<w.length) :
    frame x (3*i) (-1)=w[i] := by
  induction w generalizing i s x with
  | nil => simp at l
  | cons b w ih =>
    rw [body] at h
    cases i with
    | zero => rw [Nat.mul_zero,frame_zero];exact h.front.1
    | succ i =>
      rw [show 3*(i+1)=3+3*i by omega,frame_add,List.getElem_cons_succ]
      exact ih h.split.2 (by simpa using l)

def tick (i : Nat) := 533+39*i
def site (i : Nat) : Int := -249-18*i

theorem pin (a : Down x ((block w).make y)) (h : Mode x s) (l : i<w.length) :
    run x (tick i) (site i)=w[i] := by
  have r := Loop.released (p:=block w) a h
  have e := exposed_pin (w:=w) (d:=finish w.length) r l
  rw [atPort,frame] at e
  unfold exposed at e
  rw [Recurrent.translate,←run_add] at e
  rw [←e]
  unfold tick site
  congr 1 <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
