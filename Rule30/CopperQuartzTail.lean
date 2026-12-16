import Rule30.CopperQuartzLive

/-! An exact threshold in the indexed installation family. Every unbounded subsequence of installation numbers suffices. A separate finite preparation is still required for each number. -/
namespace Rule30.Copper.Quartz
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
local notation "a₀" => target p
local notation "w₀" => seed p w
abbrev socket (j : Nat) := Prism.socket (target p) (seed p w) j
abbrev Heard (j : Nat) := Prism.Heard (target p) (seed p w) j
def precompose (e : Encoding) (f : Word → Word) : Encoding :=
  {e with start := fun u => e.start (f u), data := fun u => e.data (f u)}

theorem substitute (e : Encoding) (f : Word → Word) (u : Word) :
    (precompose e f).row u=e.row (f u) := rfl

def encoding (p : Target) (j : Nat) : Encoding :=
  precompose (Prism.encoding (target p) j) (seed p)
abbrev x (j : Nat) := Prism.x (target p) (seed p w) j
abbrev offer (j : Nat) := Prism.tape (target p) (seed p w) j

theorem ordinary (j : Nat) : (encoding p j).row w=x p w j :=
  substitute (Prism.encoding (target p) j) (seed p) w

theorem upon {n : Nat} (e : Drain.Final p w n) (j : Nat) :
    Mark p w j ↔ n<j := by
  constructor
  · rintro ⟨u,h⟩
    exact (seen p w e j).mp (by rw [Stream,h];simp)
  intro l
  rw [show j=n+1+(j-(n+1)) by omega]
  exact ⟨_,(growth p w e _).trans (Siren.more _)⟩

theorem gate {n : Nat} (e : Drain.Final p w n) (j : Nat) :
    Heard p w j ↔ n<j :=
  (Prism.alarm (target p) (seed p w) j).trans (upon p w e j)

theorem threshold (j : Nat) :
    Watched.alarm.eventually (x p w j) ↔ ∃ n<j, Drain.Final p w n := by
  constructor
  · intro h
    have a : Yes p w := (exactTarget p w).mp (Prism.sound (target p) (seed p w) (j:=j) h)
    obtain ⟨n,_,e⟩ := Drain.terminal p w a
    exact ⟨n,(gate p w e j).mp h,e⟩
  rintro ⟨n,l,e⟩
  exact (gate p w e j).mpr l

theorem exactStamp (j : Nat) :
    Watched.alarm.eventually (x p w j) ↔ Drain.trace p w j=(Drain.machine p).place 0 [] := by
  rw [threshold]
  constructor
  · rintro ⟨n,l,e⟩
    exact Drain.after p w n e j l
  intro h
  have g : (Drain.trace p w j).tape=[] := by rw [h];rfl
  obtain ⟨n,_,e⟩ := Drain.terminal p w ((Drain.exhaustion p w).mpr ⟨j,g⟩)
  refine ⟨n,?_,e⟩
  rcases Nat.lt_trichotomy n j with l|rfl|l
  · exact l
  · change (Drain.Machine.path (Drain.initial p w) n).tape=[] at g
    rw [e.final] at g;contradiction
  exact False.elim ((e.earlier j l).1 g)

theorem lasting {i j : Nat} (l : i≤j) (h : Heard p w i) : Heard p w j := by
  obtain ⟨n,g,e⟩ := (threshold p w i).mp h
  exact (gate p w e j).mpr (by omega)

theorem everywhere (h : ¬Yes p w) (j t : Nat) :
    ¬Watched.alarm.fires (run (x p w j) t) :=
  Prism.noFalse (target p) (seed p w) (mt (exactTarget p w).mp h) j t

theorem cofinite : Yes p w ↔ ∃ n, ∀ j≥n, Watched.alarm.eventually (x p w j) := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := Drain.terminal p w h
    exact ⟨n+1,fun j l => (gate p w e j).mpr l⟩
  rintro ⟨n,h⟩
  exact (exactTarget p w).mp (Prism.sound (target p) (seed p w) (j:=n) (h n (Nat.le_refl _)))

theorem sparse (f : Nat → Nat) (h : ∀ m, ∃ n, m≤f n) :
    Yes p w ↔ ∃ n, Watched.alarm.eventually (x p w (f n)) := by
  constructor
  · intro g
    obtain ⟨j,a⟩ := (cofinite p w).mp g
    obtain ⟨n,l⟩ := h j
    exact ⟨n,a _ l⟩
  rintro ⟨n,g⟩
  exact (exactTarget p w).mp (Prism.sound (target p) (seed p w) (j:=f n) g)

end Rule30.Copper.Quartz
