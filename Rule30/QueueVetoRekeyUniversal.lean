import Rule30.QueueVetoRekeyStart

/-! One slot of the fixed unbounded source. Any positive instance
has already consumed the entire original input. Truncation is
possible only during silent warmup, and even then the reader boots
and computes the correct decision on the installed row. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def prefixOf (p : Two.CM.Table) (s : Two.CM.State) (j : Nat) :=
  (Penta.Pulse.input p s).take (Penta.Pulse.tick j+1)

open Penta.Pulse (source input tick timing)
open Penta.Chorus (flag)
open Boot (seed)
open DoubleRelay.Bobbin.Universal (initial)

namespace Universal

def deck : Panel := Rotor.Front.Pair.Compass.Chime.device [false]
theorem size : deck.P=32 := rfl
theorem clock : 2∣deck.P := by rw [size];decide

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)
local notation "K" => tick j
local notation "U" => prefixOf p s j
local notation "Z" => seed deck (prefixOf p s j)

def panel := station source deck U K r
def seen := reader source deck U K r
def arrival := whenRaw source deck U Z K r
def address := boundary source deck U Z K r
def deadline := dueAt source deck K r
def date := visit source deck U K r K

theorem fits : (U).length≤K+1 := List.length_take_le ..

theorem prefixHead :
    (line source U K).head?=(line source (input p s) K).head? :=
  Penta.Chorus.samePrefix (input p s) K timing.P (Nat.lt_succ_self K)

theorem active : line source U K≠[] := by
  intro h
  have z := prefixHead p s j
  rw [h] at z
  have q := Penta.Pulse.live p s K
  cases v : line source (input p s) K with
  | nil => exact q v
  | cons a b => rw [v] at z; exact Option.noConfusion z

theorem sampled :
    run (panel p s j r) (arrival p s j r) (address p s j r)=true ↔ flag p s j :=
  (fired source deck U _ K r clock (Boot.known deck U) (active p s j)).trans
    (by rw [prefixHead];rfl)

theorem scheduled :
    Penta.Veil.report deck (seen p s j r) (date p s j r)=true ↔ flag p s j := by
  obtain ⟨a,b,c⟩ := observe source deck U K r clock (fits p s j) K (Nat.le_refl _) (active p s j)
  have g : booked K=true := (booked_iff K).mpr ⟨j,rfl⟩
  rw [report,date,seen,decide_eq_true a,b,g,c,prefixHead,flag]
  cases (line source (input p s) K).head? with
  | none => decide
  | some d => cases d <;> decide

theorem physical :
    Penta.Veil.report deck (seen p s j r) (date p s j r)=true ↔
      run (panel p s j r) (arrival p s j r) (address p s j r)=true :=
  (scheduled p s j r).trans (sampled p s j r).symm

theorem fromRow :
    deck.P*choose source K r (readAt (date p s j r)%period K)+1=arrival p s j r :=
  ownDate source deck U K r clock (fits p s j) (active p s j)

theorem afterRead :
    deck.P*readAt (date p s j r)+1<arrival p s j r :=
  after source deck U K r clock (fits p s j) (active p s j)

theorem detects (dense : Bool) :
    Chorus.reports (panel p s j r) dense ↔ flag p s j :=
  (detection source deck U _ K r clock (Boot.known deck U) (active p s j) dense).trans
    (by rw [prefixHead];rfl)

theorem flipped (dense : Bool) :
    Chorus.reports (DoubleRelay.Bobbin.Track.Quiet.Beam.veto
      (panel p s j r) (arrival p s j r) (address p s j r)) dense ↔ ¬flag p s j :=
  (reversed source deck U _ K r clock (Boot.known deck U) (active p s j) dense).trans
    (by rw [prefixHead];rfl)

theorem generated (dense : Bool) (h : Chorus.reports (panel p s j r) dense) :
    (input p s).length≤K ∧ U=input p s := by
  have g : (input p s).length≤K := Penta.Chorus.full timing Penta.Pulse.wide
    (initial (Two.CM.program p) (Two.CM.start p s)) j r
    ((Penta.Chorus.detects p s j r).mpr ((detects p s j r dense).mp h))
  exact ⟨g,List.take_of_length_le (Nat.le_succ_of_le g)⟩

end Universal

end Rule30.QueueVeto.Rekey
