import Rule30.ForwardPulseEvent
import Rule30.ForwardDelayStart

/-!
Run one event at a time. A finite trial bound appears only to
ask whether the alarm has already fired. The unbounded observer
never needs to know in advance how many events it will encounter.
-/
namespace Rule30.ForwardPulse
open Rotor.Front.Pair.Compass
open Queue (panel code data phase production)
open Pulse (Word)
open CTS (Program Config initial next)
open ForwardSlice (Device device)
open ForwardQueue (goal Within)
open ForwardDelay (view beat setup magnitude header initialScale)

def check (d : Device) (a : Nat) (m : Option Nat) : Rig → Nat → Bool
  | s,0 => s.vote m
  | s,n+1 =>
    s.vote m || match s.reading.value with
      | none => false
      | some b => check d a m (s.advance d a b) n

def arm (d : Device) (a v : Nat) (x : Row) : Rig :=
  ⟨⟨0,d.P,v⟩,view x (opening a d.P) (-2)⟩

def trial (size a : Nat) (x : Row) (v : Nat) (m : Option Nat) :=
  let table := setup size a x
  check table a m (arm table a v x)

def detect (size a B : Nat) (x : Row) (m : Option Nat) :=
  trial size a x (magnitude x B) m

/-- The program sensor first reaches ray zero. Two pauses suffice
to reach the source ray before the first search begins. -/
theorem ready (p : Program) :
    ForwardPace.initial (data p).length+2≤opening (data p).length (panel p).P := by
  let a := (data p).length
  have pos : 0<(panel p).P := (panel p).e.positive (panel p).i
  have e : ForwardPace.scale a=(panel p).P := ForwardSlice.period p
  change ForwardPace.scale a*(a+1)+2≤opening a (panel p).P
  rw [e,opening,Nat.mul_comm (panel p).P,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc 16,Nat.one_mul]
  omega

theorem beginEvent (p : Program) (a : Nat) (w : Word) :
    arm (device p) a (beat p (Queue.limit 0 w)) ((code p).row w)=event p 0 a w := by
  have h : (panel p).source= -2 := rfl
  simp [arm,event,base,rail,h,ForwardSlice.period,shape,Queue.phase,beat,Queue.encoded]

theorem turn (p : Program) (k : Nat) (b : Bool) (w : Word) :
    next (Config.mk (phase p (3*k)) (b::w))=
      Config.mk (phase p (3*(k+1))) (w++production p (3*k) b) := by
  have q := Queue.rotation p (3*k)
  rw [Nat.mul_succ]
  cases b <;> simp [next,production] <;> exact Fin.ext q

theorem exact (p : Program) (a k : Nat) (w : Word) (m : Option Nat) (n : Nat) :
    check (device p) a m (event p k a w) n=true ↔
      Within m (Config.mk (phase p (3*k)) w) n := by
  induction n generalizing k w with
  | zero => rw [check,report,ForwardQueue.now]
  | succ n ih =>
    rw [check,Bool.or_eq_true,report,head]
    cases w with
    | cons b w =>
      dsimp only [List.head?]
      rw [advance,ih,ForwardQueue.onward,turn]
    | nil =>
      let v := Config.mk (phase p (3*k)) []
      have e : v.tape.head?=none := rfl
      change goal m v ∨ false=true ↔ Within m v (n+1)
      simp [Within,ForwardSlice.silent e]
      exact fun _ => ⟨0,Nat.zero_le _⟩

theorem prepared (p : Program) (a : Nat) (w : Word) (m : Option Nat) (n : Nat) :
    check (device p) a m
        (arm (device p) a (beat p (Queue.limit 0 w)) ((code p).row w)) n=true ↔
      Within m (initial p w) n := by
  rw [beginEvent,exact]
  simp [initial,phase]

variable {p : Program} {w : Word} {B : Nat}

theorem byStep (g : Span.covers ((code p).row w) B) (m : Option Nat) (n : Nat) :
    detect p.size (data p).length B ((code p).row w) m n=true ↔
      Within m (initial p w) n := by
  rw [detect,trial,initialScale g,header,prepared]

theorem observed (g : Span.covers ((code p).row w) B) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔
      ∃ n, detect p.size (data p).length B ((code p).row w) m n=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,(byStep g m n).mpr ⟨n,Nat.le_refl _,h⟩⟩
  rintro ⟨n,h⟩
  obtain ⟨k,_,v⟩ := (byStep g m n).mp h
  exact ⟨k,v⟩

end Rule30.ForwardPulse
