import Rule30.ForwardLoomFunnelRun
import Rule30.CompassBellApertureSevenSoundPortLive

/-! All commands at one phase and all port trials after a
common latency. A launch time identifies a genuine trial. Only
the terminal launch is claimed to drive that trial causally. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry renaming flip → flipCell
open Watched.Control.Seven.Edge.Sound (Break Rings face beat Ticks alarmBit)
open Watched.Control.Seven.Edge.Sound.Port
  (Armed test sample Clear Front Fired characterize necessary live)

variable (xs : Word) (v : Bool)

def latency (m : Nat) := delay (spec m true).ticks+1
def trial (m i : Nat) := 72+129*(16*period m)+16*i
def final := trial xs.length (stamp xs true (size xs.length+1))

theorem base : Armed (board xs v) := by
  have g := Nat.le_of_lt (fits xs v)
  refine ⟨(spec xs.length v).restored g,?_⟩
  intro i hi
  have z := delayed xs
  apply (spec xs.length v).common g
  change i≤contact xs
  unfold cadence at z
  omega

theorem phase (i : Nat) : test (trial xs.length (stamp xs v i))+8=
    atTick xs v i+latency xs.length := by
  unfold test trial atTick latency delay span Bridge.ticks cadence
  rw [show (spec xs.length true).horizon=period xs.length from rfl]
  omega

theorem firstDate : failure xs=contact xs+latency xs.length := by
  change contact xs+delay (spec xs.length true).ticks+1=_
  rw [Nat.add_assoc]
  rfl

theorem endDate : failure xs=test (final xs)+8 := by
  rw [firstDate,←time,←phase]
  rfl

theorem dark : Rings (board xs false) :=
  (spec xs.length false).low (Nat.le_of_lt (fits xs false)) (literal xs false)

theorem signal : Break (board xs true) (failure xs) :=
  (spec xs.length true).high (Nat.le_of_lt (fits xs true)) (literal xs true)

theorem sequence : Clear (board xs v) (final xs) ∧
    sample (board xs v) (final xs)=(!v) ∧
    (v=false → ∀i,sample (board xs v) i=true) := by
  cases v with
  | false =>
    have g := (characterize (base xs false)).2.2.mp (dark xs)
    exact ⟨fun i _ => g i,g _,fun _ => g⟩
  | true =>
    have h := signal xs
    rw [endDate] at h
    have g := necessary (base xs true) h
    exact ⟨g.1,g.2,by simp⟩

theorem command (i : Nat) (l : i≤size xs.length) :
    let x := board xs v
    let t := atTick xs v i
    let k := trial xs.length (stamp xs v i)
    let z := run x (test k)
    Ticks (run x t) ∧ test k+8=t+latency xs.length ∧
    sample x k=true ∧ Front z ∧ z 4=true ∧
    (∀b,alarmBit.fires (run (Tower.trial z 4 b) 8) ↔ b=false) ∧ Fired (flipCell z 4) := by
  have g := prior xs v i l
  have p := phase xs v i
  have e : trial xs.length (stamp xs v i)<final xs := by
    have h := endDate xs
    rw [firstDate] at h
    unfold test at p h
    omega
  have h := (sequence xs v).1
  exact ⟨(spec xs.length v).clocked (Nat.le_of_lt (fits xs v)) _ (Nat.le_of_lt g),
    p,h _ e,live (base xs v) (n:=trial xs.length (stamp xs v i)) (fun j b => h j (by omega))⟩

theorem terminal :
    Ticks (run (board xs true) (contact xs)) ∧
    sample (board xs true) (final xs)=false ∧
    Break (board xs true) (contact xs+latency xs.length) := by
  refine ⟨?_,(sequence xs true).2.1,by rw [←firstDate];exact signal xs⟩
  rw [←time]
  exact (spec xs.length true).clocked (Nat.le_of_lt (fits xs true)) _
    (Nat.le_of_eq (time xs))

end Rule30.ForwardLoom.Funnel
