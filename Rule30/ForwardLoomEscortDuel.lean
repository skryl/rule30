import Rule30.ForwardLoomEscortGate
import Rule30.ForwardLoomPhaseInterval

/-! At one common strobe the generated marked launch chooses a
comparison direction. The other source is in an unmarked rewrite. -/
namespace Rule30.SparseTag.Tuned.Escort
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (Script)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Focus.Path (state elapsed)
open Duel (raw)

variable (m : Nat) (w : Script) (k : Nat) (b : Bool)

def gate : Gate where
  work := w
  limit := k
  ref := basis (Duel.size m m)
  address := Duel.address (Duel.size m m)
  age := age (Duel.size m m)

def rank := launch 0 (raw m m b)
def row := (gate m w k).row (rank m b)
def edit := (gate m w k).edited (rank m b)
def meter := (gate m w k).meter (rank m b) (Focus.power
  (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem sample :
    (gate m w k).sample (rank m b)=opening m m b (plan m m).tap :=
  (input m m b).symm

theorem receives : (gate m w k).answer (rank m b)=b := by
  have h := ((gate m w k).letter (rank m true) (positive m)).mpr rfl
  rw [Gate.answer,sample,(pair m).2,beq_iff_eq] at h
  rw [Gate.answer,sample,←h]
  cases b
  · rw [(pair m).1]
    simp
  rw [(pair m).2]
  simp

theorem result : detector.eventually (row m w k b) ↔ ForwardLoom.Weave.score w b<k := by
  rw [row,Gate.heard,receives]
  rfl

theorem changed : detector.eventually (edit m w k b) ↔ ForwardLoom.Weave.score w (!b)<k := by
  rw [edit,Gate.intervention,receives]
  rfl

theorem loaded : (meter m w k b).Loaded program :=
  Gate.calibrated _ _ _ (Focus.agedLoaded _ _ (Focus.literal _))

theorem moving (i : Nat) (h : Focus.Path.live program (raw m m b) (i+1)) :
    let c := meter m w k b
    let z := elapsed program (raw m m b) i
    let s := state program (raw m m b) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row z) d ↔ d=t) ∧
        z+t=elapsed program (raw m m b) (i+1) ∧ c.State (CTS.next s) (z+t) :=
  Focus.Path.move (loaded m w k b) rfl h

theorem contact :
    let c := meter m w k b
    let t := (gate m w k).ticks
    let a := Duel.address (Duel.size m m)
    let r := (gate m w k).pin
    c.x=row m w k b ∧ c.tap (a+1)+↑t=r ∧
    run c.x t r=c.row (age (Duel.size m m)) (c.tap (a+1)) ∧
    (∀ u≤t, ¬detector.fires (run c.x u)) :=
  Gate.present (gate m w k) (rank m b) (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem common : (gate m w k).ticks=ticks (Duel.size m m) := rfl

end Rule30.SparseTag.Tuned.Escort
