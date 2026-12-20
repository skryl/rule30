import Rule30.GridRevisitPhaseForkWakeSubtractLane
import Rule30.TrackSpoolQuotientDelayTrailPanel

/-!
An unbounded clock before the serial input. The panel at initialization
is finite, with one final 1 and zeros beyond it. Waiting k full cycles
computes k on that same western half-row. The receiver and subsequent
serial lanes preserve each first distinguishing bit of this clock.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Dial
open Arithmetic (Transform Unitriangular Tape iterate)
open TrackSpool.Quotient.Delay
open Trail (Panel)
open HiddenTile (Strip)
open LampStop.Octave.Half.Band (Idle)
open Ruler (frame)
open Loop (port due)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

variable (p : Panel)

theorem front (t : Nat) : Accumulator.Front (flow idleClock t p.initial) (p.width+2*t) := by
  induction t with
  | zero => exact p.front 0
  | succ t ih =>
    rw [flow,show p.width+2*(t+1)=p.width+2*t+2 by omega]
    exact ih.next _

def lap : Transform := fun x =>
  Time.toggle p.initial (flow idleClock 36720 (Time.toggle p.initial x))

theorem laps (k : Nat) :
    iterate (lap p) k Odometer.blank=Time.toggle p.initial (flow idleClock (36720*k) p.initial) := by
  induction k with
  | zero =>
    funext i
    change false=(p.initial i ^^ p.initial i)
    simp
  | succ k ih =>
    rw [iterate]
    change lap p (iterate (lap p) k Odometer.blank)=_
    rw [ih,lap,Time.twice,Nat.mul_succ,roll]

theorem lap_law (m : Nat) : Unitriangular (fun x =>
    Time.toggle p.initial (flow idleClock m (Time.toggle p.initial x))) :=
  ((Time.lawful p.initial).comp (law idleClock m)).comp (Time.lawful p.initial)

def counter : Odometer.Clock where
  step := lap p
  lawful := lap_law p 36720
  bound := fun i => p.width+2*(36720*2^i)
  live := by
    intro i
    have a : 0<2^i := Nat.two_pow_pos _
    have s : Accumulator.Front p.initial p.width := p.front 0
    rw [laps,Time.toggle,(front p (36720*2^i)).1,s.2 _ (by omega)]
    rfl

def tap (i : Nat) := (counter p).tap i
def pre : Transform := fun y =>
  flow First.pad.guide 14 (flow idleClock 55318 (Time.toggle p.initial y))
def process (c : Bool) (n : Nat) : Transform := fun y =>
  Lane.lens port (First.pad.out c) n (pre p y)
def date (k : Nat) := 55332+36720*k

theorem bounds (i : Nat) : i≤tap p i ∧ tap p i≤p.width+73440*2^i := by
  refine ⟨?_,by have h : tap p i≤p.width+2*(36720*2^i) := (counter p).bounded i;omega⟩
  induction i with
  | zero => omega
  | succ i ih =>
    have e : tap p i<tap p (i+1) := (counter p).grows i
    omega

theorem lens_law (m r : Nat) (c : Bool) (n : Nat) :
    Unitriangular (fun x => Lane.lens port (First.pad.out c) n
      (flow First.pad.guide r (flow idleClock m (Time.toggle p.initial x)))) :=
  (((Time.lawful p.initial).comp (law idleClock m)).comp (law First.pad.guide r)).comp
    (Lane.law port (First.pad.out c) n)

theorem lawful (c : Bool) (n : Nat) : Unitriangular (process p c n) :=
  lens_law p 55318 14 c n

variable {p} {x : Row} {k n : Nat} {c : Bool}

def Ready (x : Row) (p : Panel) (k : Nat) (c : Bool) :=
  Loop.Incoming x k c 0 ∧ Time.west x port=p.initial

theorem Ready.reached (h : Ready x p k c) :
    let y := frame x (date k)
    Time.west y port=pre p ((counter p).state k) ∧ Strip y port 6 (First.pad.out c) := by
  have g : Idle idleClock x port (due k) := h.1.2.1
  have z := h.1.2.2
  rw [Nat.sub_zero] at z
  have s : Strip (frame x (due k)) First.pad.ray
      (First.pad.width+Table.size false c c) (First.pad.advance c 0) := by
    simpa only [First.pad,Pad.ray,Int.natCast_zero,Int.sub_zero,Nat.zero_add,
      Pad.advance,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using z
  obtain ⟨f,b⟩ := First.pad.fly First.valid s
  dsimp only
  rw [show date k=due k+14 by unfold date due;omega,Ruler.add]
  refine ⟨?_,b⟩
  change Idle First.pad.guide (frame x (due k)) port 14 at f
  have e : (counter p).state k=Time.toggle p.initial (flow idleClock (36720*k) p.initial) :=
    by simp only [Odometer.Clock.state,counter,laps]
  rw [physical f,physical g,h.2,pre,e,Time.twice,show due k=36720*k+55318 by unfold due;omega,roll]

theorem Ready.passed (h : Ready x p k c) (l : n≤3) :
    Lane.lane (frame x (date k)) port n=process p c n ((counter p).state k) := by
  obtain ⟨a,b⟩ := h.reached
  rw [Lane.hardware b (by omega : 2*n≤6),a]
  rfl

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Dial
