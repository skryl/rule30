import Rule30.GridRevisitPhaseForkWakeSubtractHold

/-!
Waiting one additional cycle acts by a unitriangular permutation even
after the launch guide. Thus the late signal retains the whole delay.
The zero-launch western row is exactly blank, so the very first high
for delay 2^i occurs on tap i.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
open Arithmetic (Tape Transform Unitriangular iterate)
open TrackSpool.Quotient.Delay hiding blank
open LampStop.Octave.Half.Band (Clock)
open HiddenTile.Relay (put)
open Odometer (blank)
open Loop (port due)
open Ruler (frame)
set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

def fit (x : Row) : Row := fun i =>
  if i<port then base (port-1-i).toNat else x i
def load (k : Nat) (c : Bool) := fit (Loop.program k c 0)
def idle (c : Bool) := fit (Loop.dormant c 0)
def row (k : Nat) (c : Bool) := frame (load k c) (Dial.date k)
def seen (k : Nat) := flow First.pad.guide 14 (flow idleClock (due k) base)
def cycle : Transform := fun v =>
  flow First.pad.guide 14 (flow late 36720 (rewind First.pad.guide 14 v))

theorem ready (k : Nat) (c : Bool) : Ready (load k c) k c := by
  constructor
  · refine (Loop.incoming k c 0).congr ?_
    intro i h
    rw [load,fit,if_neg (by omega)]
  funext i
  rw [Time.west,load,fit,if_pos (by omega),show (port-1-(port-1-↑i)).toNat=i by omega]

theorem pin (k : Nat) (c : Bool) :
    idle c (query 0 (4*k))=true ∧ put (idle c) (query 0 (4*k)) false=load k c := by
  have h : port≤query 0 (4*k) := by unfold query home port;omega
  obtain ⟨g,z⟩ := Loop.pin k c 0
  constructor
  · rw [idle,fit,if_neg (by omega),g]
  rw [load,←z,idle]
  funext i
  by_cases l : i<port
  · rw [put,if_neg (by omega),fit,fit,if_pos l,if_pos l]
  simp only [put,fit,if_neg l]

theorem west (k : Nat) (c : Bool) : Time.west (row k c) port=seen k := (ready k c).launch.1

theorem zero : seen 0=blank := (west 0 false).symm.trans (ready 0 false).zero

theorem undo_law (g : Clock) (t : Nat) : Unitriangular (rewind g t) := by
  intro u v i a
  have e (n : Nat) (h : Arithmetic.Agree n u v) :
      Arithmetic.Agree n (rewind g t u) (rewind g t v) := by
    induction n with
    | zero => intro j l;omega
    | succ n ih =>
      have f := ih (fun j l => h j (by omega))
      intro j l
      by_cases b : j<n
      · exact f j b
      have z := law g t _ _ n f
      rw [recover,recover,h n (by omega)] at z
      rw [show j=n by omega]
      simpa using z.symm
  have z := law g t _ _ i (e i a)
  rw [recover,recover] at z
  exact z.symm

theorem restore (g : Clock) (t : Nat) (v : Tape) : rewind g t (flow g t v)=v := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have a := law g t (rewind g t (flow g t v)) v i ih
    rw [recover] at a
    simpa using a.symm

theorem cycle_law : Unitriangular cycle := by
  have h (n t : Nat) : Unitriangular (fun v =>
      flow First.pad.guide t (flow late n (rewind First.pad.guide t v))) :=
    ((undo_law First.pad.guide t).comp (law late n)).comp (law First.pad.guide t)
  exact h 36720 14

theorem split (k t : Nat) (v : Tape) :
    flow idleClock (due k+t) v=flow late t (flow idleClock (due k) v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : input idleClock (due k+t)=input late t := by
      simp only [input,late,idleClock,Table.clock,
        show (603+(due k+t))%68=(603+(due 0+t))%68 by unfold due;omega]
    rw [←Nat.add_assoc]
    simp only [flow,ih,e]

theorem turns (k : Nat) : iterate cycle k blank=seen k := by
  induction k with
  | zero => exact zero.symm
  | succ k ih =>
    rw [iterate]
    change cycle (iterate cycle k blank)=_
    rw [ih,cycle,seen,restore,seen,show due (k+1)=due k+36720 by unfold due;omega,split]

theorem high {u : Tape} {i n : Nat} (h : i≤n) (e : u i=true) :
    u (Odometer.first u n)=true := by
  obtain ⟨a,b,c⟩ := Odometer.first_spec u n
  cases f : u (Odometer.first u n) with
  | true => rfl
  | false =>
    have d := c f
    by_cases r : i<n
    · have g : u i=false := b i (by omega)
      simp [e] at g
    rw [show Odometer.first u n=i by omega,e] at f
    contradiction

def bound (i : Nat) := Odometer.first (seen (2^i)) (27+73440*2^i)

def counter : Odometer.Clock where
  step := cycle
  lawful := cycle_law
  bound := bound
  live := by
    intro i
    obtain ⟨r,f,e⟩ := (ready (2^i) false).positive (Nat.two_pow_pos _)
    rw [turns,bound]
    have g := e.1
    change Time.west (row (2^i) false) port _=true at g
    rw [west] at g
    exact high (by omega) g

theorem state (k : Nat) : counter.state k=seen k := by
  simp only [Odometer.Clock.state,counter,turns]

theorem bounded (i : Nat) : i≤counter.tap i ∧ counter.tap i≤27+73440*2^i := by
  refine ⟨?_,Nat.le_trans (counter.bounded i) (Odometer.first_spec _ _).1⟩
  induction i with
  | zero => omega
  | succ i ih => have := counter.grows i;omega

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
