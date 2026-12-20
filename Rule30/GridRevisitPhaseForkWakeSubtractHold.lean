import Rule30.GridRevisitPhaseForkWakeSubtractDialRead

/-!
The on-time command leaves a completely blank western half-row.
If the command is late, the first fourteen extra idle ticks leave
a finite nonempty patch there. Its westernmost high then moves
unconditionally at speed one to the west, including through launch.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
open Arithmetic (Tape act drive)
open TrackSpool.Quotient.Delay hiding blank
open LampStop.Octave.Half.Band (Clock Idle)
open Accumulator (Front)
open Odometer (blank)
open HiddenTile (Strip)
open Loop (port due)
open Ruler (frame)
set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

def target := rewind First.pad.guide 14 blank
def base := rewind idleClock (due 0) target
def late (i : Nat) := idleClock (due 0+i)
def patch := flow late 14 target
def Ready (x : Row) (k : Nat) (c : Bool) :=
  Loop.Incoming x k c 0 ∧ Time.west x port=base

def two (g : Clock) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | t+1 =>
    let d := two g a b t
    let u := input g t
    (d.1 ^^ (u.1 || u.2),d.2 ^^ (d.1 || u.1))

theorem pair (g : Clock) (v : Tape) (t : Nat) :
    (flow g t v 0,flow g t v 1)=two g (v 0) (v 1) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [two,←ih,flow]
    rfl

theorem fired : patch 1=true := by
  have z : two First.pad.guide (target 0) (target 1) 14=(false,false) := by
    rw [←pair,target,recover]
    rfl
  have checked : ∀a b,two First.pad.guide a b 14=(false,false) →
      two late a b 14=(false,true) := by decide +kernel
  have e := checked _ _ z
  rw [←pair] at e
  exact congrArg Prod.snd e

theorem inside (g h : Clock) (v : Tape) (t i : Nat) (l : 2*t≤i) :
    flow g t v i=flow h t v i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    match i with
    | 0 | 1 => omega
    | i+2 => simp only [flow,act,drive,ih (i+2) (by omega),ih (i+1) (by omega),ih i (by omega)]

theorem end_of {u : Tape} {n : Nat} (a : u 1=true) (b : ∀i,n≤i → u i=false) :
    ∃r,r<n ∧ Front u r := by
  induction n with
  | zero => have := b 1 (by omega);simp [a] at this
  | succ n ih =>
    cases z : u n with
    | true => exact ⟨n,by omega,z,fun i h=>b i (by omega)⟩
    | false =>
      obtain ⟨r,l,m⟩ := ih (fun i h=>by
        by_cases e : i=n
        · rwa [e]
        exact b i (by omega))
      exact ⟨r,by omega,m⟩

theorem edge : ∃r,r<28 ∧ Front patch r := by
  apply end_of fired
  intro i l
  rw [patch,inside late First.pad.guide _ 14 i l,target,recover]
  rfl

theorem spread {x : Row} {n : Nat} (h : Front (Time.west x port) n) (t : Nat) :
    Front (Time.west (frame x t) port) (n+2*t) := by
  induction t with
  | zero => rwa [Ruler.origin,Nat.mul_zero,Nat.add_zero]
  | succ t ih =>
    have at' (i : Nat) :
        Time.west (frame x (t+1)) port (i+2)=
        (Time.west (frame x t) port (i+2) ^^
          (Time.west (frame x t) port (i+1) || Time.west (frame x t) port i)) := by
      simp only [Time.west,HiddenTile.advance,localRule]
      congr 3 <;> omega
    rw [show n+2*(t+1)=n+2*t+2 by omega]
    constructor
    · rw [at',ih.1,ih.2 _ (by omega),Bool.or_true];rfl
    rintro (_|_|i) l
    · omega
    · omega
    rw [at',ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

variable {x : Row} {k : Nat} {c : Bool}

theorem Ready.prepared (h : Ready x k c) : Time.west (frame x (due 0)) port=target := by
  have r : Idle idleClock x port (due 0) := fun i l=>h.1.2.1 i (by unfold due at *;omega)
  rw [physical r,h.2,base,recover]

theorem Ready.intermediate (h : Ready x k c) (l : 0<k) :
    Time.west (frame x (Dial.date 0)) port=patch := by
  have r : Idle late (frame x (due 0)) port 14 := by
    intro i b
    rw [←Ruler.add]
    exact h.1.2.1 _ (by unfold due;omega)
  rw [show Dial.date 0=due 0+14 by rfl,Ruler.add,physical r,h.prepared]
  rfl

theorem Ready.launch (h : Ready x k c) :
    let y := frame x (Dial.date k)
    Time.west y port=flow First.pad.guide 14 (flow idleClock (due k) base) ∧
      Strip y port 6 (First.pad.out c) := by
  have g : Idle idleClock x port (due k) := h.1.2.1
  have z := h.1.2.2
  rw [Nat.sub_zero] at z
  have s : Strip (frame x (due k)) First.pad.ray
      (First.pad.width+Table.size false c c) (First.pad.advance c 0) := by
    simpa only [First.pad,Pad.ray,Int.natCast_zero,Int.sub_zero,Nat.zero_add,
      Pad.advance,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using z
  obtain ⟨f,b⟩ := First.pad.fly First.valid s
  dsimp only
  rw [show Dial.date k=due k+14 by unfold Dial.date due;omega,Ruler.add]
  refine ⟨?_,b⟩
  change Idle First.pad.guide (frame x (due k)) port 14 at f
  rw [physical f,physical g,h.2]

theorem Ready.zero (h : Ready x 0 c) : Time.west (frame x (Dial.date 0)) port=blank := by
  rw [h.launch.1,base,recover,target,recover]

theorem Ready.positive (h : Ready x k c) (l : 0<k) :
    ∃r,r<28 ∧ Front (Time.west (frame x (Dial.date k)) port) (r+73440*k) := by
  obtain ⟨r,f,e⟩ := edge
  rw [←h.intermediate l] at e
  have z := spread e (36720*k)
  rw [←Ruler.add,show Dial.date 0+36720*k=Dial.date k by unfold Dial.date;omega,
    show 2*(36720*k)=73440*k by omega] at z
  exact ⟨r,f,z⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
