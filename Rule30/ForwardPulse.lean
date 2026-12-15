import Rule30.ForwardPulseShift

/-!
A two-cell sensor, two growing external timing units and an
optional preliminary sweep on a second pair. The two pairs read
the same unedited orbit. With the preliminary sweep only the two
fixed dimensions of the program are supplied. The synchronization
bell and the scaling of the clocks remain external operations.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel code data phase)
open Pulse (Word)
open CTS (Program Config initial next)
open ForwardSlice (Device device)
open ForwardQueue (goal Within)
open ForwardDelay (beat setup)

/-- A single pair starting with just the length class of the input. -/
theorem one (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔ ∃ n,
      trial p.size (data p).length ((code p).row w) ((panel p).P*8^w.length) m n=true := by
  have h := Span.queueStart p w
  have e : beat p (Queue.limit 0 w)=(panel p).P*8^w.length := by
    rw [beat,Queue.limit,Nat.zero_add,Nat.pow_mul]
  have z := observed h m
  simp only [detect,ForwardDelay.initialScale h,e] at z
  exact z

def watch (d : Device) (a : Nat) (m : Option Nat) : Rig → Nat → Bool
  | s,0 => s.vote m
  | s,n+1 =>
    s.vote m || match s.reading.value with
      | none => false
      | some b => watch d a m (s.shifted d a b) n

def listen (size a : Nat) (x : Row) (m : Option Nat) (n : Nat) :=
  match seek (scout (ForwardPace.scale a) x) n with
  | none => false
  | some v =>
    let y := frame x (release v)
    let d := setup size a y
    watch d a m (arm d a v y) n

theorem correct (p : Program) (a k : Nat) (w : Word) (m : Option Nat) (n : Nat) :
    watch (device p) a m (delayed p k a w) n=true ↔
      Within m (Config.mk (phase p (3*k)) w) n := by
  induction n generalizing k w with
  | zero => rw [watch,delayed,report,ForwardQueue.now]
  | succ n ih =>
    rw [watch,Bool.or_eq_true,delayed,report,head]
    cases w with
    | cons b w =>
      dsimp only [List.head?]
      rw [←delayed,continuing,ih,ForwardQueue.onward,turn]
    | nil =>
      let v := Config.mk (phase p (3*k)) []
      have e : v.tape.head?=none := rfl
      change goal m v ∨ false=true ↔ Within m v (n+1)
      simp [Within,ForwardSlice.silent e]
      exact fun _ => ⟨0,Nat.zero_le _⟩

theorem bounded (p : Program) (w : Word) (m : Option Nat) (n : Nat) :
    listen p.size (data p).length ((code p).row w) m n=true ↔
      w.length≤n ∧ Within m (initial p w) n := by
  have e : ForwardPace.scale (data p).length=(panel p).P := ForwardSlice.period p
  rw [listen,e,measured]
  by_cases h : w.length≤n
  · rw [if_pos h]
    dsimp only
    rw [lateHeader,start,correct,and_iff_right h]
    simp [initial,phase]
  simp [h]

theorem two (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔
      ∃ n, listen p.size (data p).length ((code p).row w) m n=true := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨w.length+k,(bounded ..).mpr ⟨by omega,k,by omega,h⟩⟩
  rintro ⟨n,e⟩
  obtain ⟨_,k,_,h⟩ := (bounded ..).mp e
  exact ⟨k,h⟩

theorem ordinary (p : Program) (w : Word) :
    Halts next CTS.halted (initial p w) ↔
      ∃ n, listen p.size (data p).length ((code p).row w) none n=true :=
  two p w none

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔ ∃ n,
      listen p.prog.size (data p.prog).length ((code p.prog).row w)
        (some p.mark.val) n=true := by
  rw [←two]
  simp [Halts,goal,Plan.Target.marked,Fin.ext_iff]

end Rule30.ForwardPulse
