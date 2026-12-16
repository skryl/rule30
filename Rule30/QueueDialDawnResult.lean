import Rule30.QueueDialDawnTrain

/-! All compiled Penta instances use the same 13-site aperture. Retries can be arbitrarily sparse, with any complete 68-tick subinterval of each enabled window. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live

private theorem ample {α : Type} (v : List α) : 527≤Penta.Tempo.F v := by
  rw [Penta.Tempo.F];exact Nat.le_add_left ..

private theorem initial (f b : Nat) (hf : 527≤f) (l : 20*f≤b) : 15803≤10*f+b-7 := by omega

theorem large (j : Nat) : 15803≤tick j := by
  induction j with
  | zero =>
    rw [Penta.Pulse.firstTick]
    exact initial _ _ (ample (Penta.Twin.alphabet DoubleRelay.Bobbin.Universal.size)) Penta.Pulse.wide
  | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (Penta.Pulse.tick_grows j))

variable (a : Shift) (p : Two.CM.Table) (s : Two.CM.State)

def reports (j : Nat) := seen a source (input p s) (tick j)
def admits (t : Nat) := ∃j,enabled a source (input p s) (tick j) t
def localHigh (t : Nat) := glyph (seed source (input p s)) t=true

theorem valid (n t h r : Nat) :
    let w := input p s
    reached a source w n t h r ↔ t=pulse source w n ∧ h=front w n ∧ r=rear source w n :=
  route _ _ _ _ (compiled p s) _ _ _ (fun j _ => live p s j)

theorem binary (n : Nat) :
    (∃k,observed a source (input p s) n k true) ↔
      (flow source (input p s) n).head?=some true :=
  heard _ _ _ _ (compiled p s) (live p s n)

theorem sustained (n : Nat) :
    full a source (input p s) n ↔ (flow source (input p s) n).head?=some true :=
  Dawn.sustained _ _ _ _ (compiled p s) (live p s n)

theorem correct (j : Nat) :
    reports a p s j ↔ (flow source (input p s) (tick j)).head?=some true :=
  Dawn.correct _ _ _ _ (compiled p s) (live p s _)
    (Nat.le_trans (by decide : 19≤15803) (large j))

theorem strip (j c : Nat) (fit : c+67≤tick j+28) :
    once a source (input p s) (tick j) c ↔
      (flow source (input p s) (tick j)).head?=some true :=
  interval _ _ _ _ (compiled p s) (live p s _) c fit

theorem detected : (∃t,admits a p s t ∧ localHigh p s t) ↔ Two.CM.Terminates p s := by
  have e := (exists_congr (correct a p s)).trans (Penta.Pulse.terminates p s)
  apply Iff.trans _ e
  constructor
  · rintro ⟨t,⟨j,l⟩,h⟩;exact ⟨j,t,l,h⟩
  rintro ⟨j,t,l,h⟩;exact ⟨t,⟨j,l⟩,h⟩

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ reports a p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => correct a p s j

theorem sparse (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat)
    (c : Nat → Nat) (fit : ∀j,c j+67≤tick j+28) :
    (∃j,cut≤j ∧ service j ∧ once a source (input p s) (tick j) (c j)) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => strip a p s j _ (fit j)

theorem permanent :
    (∃i,∀j,i≤j → reports a p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.permanent p s)
  exact exists_congr fun j => forall_congr' fun _ => forall_congr' fun _ => correct a p s _

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
