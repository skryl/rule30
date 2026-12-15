import Rule30.ForwardPulseClock

/-!
The event invariant identifies a physical view on the original
unedited orbit. Every successful read reaches the view for the next
launch after a relative wait. Neither the tape nor the absolute
time nor the ray index occurs in the operational controller.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel install production)
open Pulse (Word)
open CTS (Program Config)
open ForwardSlice (Device device)
open ForwardQueue (goal)
open ForwardDelay (view beat along)

structure Rig where
  clock : Clock
  scene : Row

def Rig.reading (s : Rig) := sense s.clock.front s.scene

def Rig.advance (s : Rig) (d : Device) (a : Nat) (b : Bool) : Rig :=
  ⟨s.clock.next d b,frame s.reading.scene (s.clock.wait d a b)⟩

def Rig.vote (s : Rig) : Option Nat → Bool
  | none => s.reading.value.isNone
  | some i => decide (s.clock.index=i) && (s.reading.value==some true)

/-- Proof coordinates for the pair parked at the last contact. -/
def base (p : Program) : Nat → Nat
  | 0 => 0
  | n+1 => (panel p).distance (3*n+3)/2

def event (p : Program) (n a : Nat) (w : Word) : Rig :=
  ⟨shape p (3*n) w,view (install p (3*n) w) (opening a (beat p (3*n)))
    (rail (panel p).source (base p n))⟩

theorem position (p : Program) (n : Nat) :
    2*base p n<(panel p).distance (3*n+1) := by
  cases n with
  | zero => exact ((panel p).geometry _).1
  | succ n => exact deeper (q:=panel p) (by omega : 3*n+3<3*(n+1)+1)

theorem head (p : Program) (n a : Nat) (w : Word) :
    (event p n a w).reading.value=w.head? :=
  symbol p (3*n) a w (position p n)

theorem report (p : Program) (n a : Nat) (w : Word) (m : Option Nat) :
    (event p n a w).vote m=true ↔ goal m (Config.mk (Queue.phase p (3*n)) w) := by
  cases m with
  | none =>
    rw [Rig.vote,head,goal,CTS.halted]
    cases w <;> simp
  | some i =>
    rw [Rig.vote,head]
    simp [event,shape,goal]

theorem settle (p : Program) (j a : Nat) (b : Bool) (w : Word) (i : Int) :
    frame (view (install p j (b::w)) (closing a (beat p j)) i)
      ((shape p j (b::w)).wait (device p) a b)=
      view (install p (j+3) (w++production p j b)) (opening a (beat p (j+3))) i := by
  rw [along,delay,←Queue.result]
  funext u
  rw [view,view,Ruler.add]
  rfl

theorem advance (p : Program) (n a : Nat) (b : Bool) (w : Word) :
    (event p n a (b::w)).advance (device p) a b=
      event p (n+1) a (w++production p (3*n) b) := by
  rw [event,Rig.advance,Rig.reading]
  simp only [show (shape p (3*n) (b::w)).front=beat p (3*n) from rfl,
    full p (3*n) a b w (position p n),grow,settle,event,Nat.mul_succ,anchor,show base p (n+1)=(panel p).distance (3*n+3)/2 from rfl]

theorem sameClock (p : Program) (n a : Nat) {u v : Word} (h : u.length=v.length) :
    (event p n a u).clock=(event p n a v).clock := by
  simp [event,shape,Queue.limit,h]

theorem opposite (p : Program) (n a : Nat) (w : Word) :
    (event p n a (false::w)).clock=(event p n a (true::w)).clock ∧
    (event p n a (false::w)).reading.value=some false ∧
    (event p n a (true::w)).reading.value=some true :=
  ⟨sameClock p n a (by simp),head p n a (false::w),head p n a (true::w)⟩

theorem immediate (p : Program) (n a : Nat) (w : Word) :
    w.head?=some true ↔
      (window (8*(event p n a w).clock.front) (event p n a w).scene).bit=false := by
  rw [←head p n a w,Rig.reading,sense]
  cases (window (8*(event p n a w).clock.front) (event p n a w).scene).bit
  · simp
  simp

end Rule30.ForwardPulse
