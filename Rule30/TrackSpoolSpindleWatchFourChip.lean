import Rule30.TrackSpoolSpindleWatchFour

/-!
Eleven primitive operations suffice. Each consumes 23 sites and
takes 14 ticks. All 32 choices of extra eastern data are accepted
for every packet state and operation.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000
set_option Elab.async false

abbrev Chip := Fin 11
def lookup (n : Nat) (q : State) : State := ⟨(n/4^q.val)%4,Nat.mod_lt _ (by decide)⟩
def truth (p : Chip) := (0xf6b053da2612bd87636cb4 >>> (8*p.val))%256
def action (p : Chip) := lookup (truth p)
def bits (p : Chip) :=
  (0x7cfc6839344513f85b5899201129aa1263a737ac7c103d84062e0f7de9741295a6 >>> (24*p.val))%2^23
def chip (p : Chip) : Part := ⟨23,14,bits p,by decide,Nat.mod_lt _ (by decide)⟩

theorem check : ∀p : Chip,∀q : State,∀u : Fin 32,
    advance (2^23*(4096*u.val+word q)+bits p) 14%4096=word (action p q) := by
  decide +kernel

variable {x : Row} {j : Int} {p : Chip} {q : State} {ps : List Part}

theorem step (h : Port x j q) (s : StripPlan.Ready x j (chip p::ps)) :
    Port (frame x 14) (j-23) (action p q) ∧ StripPlan.Ready (frame x 14) (j-23) ps := by
  obtain ⟨u,v⟩ := Burst.room h (readout q).1 5
  have z := HiddenTile.Pace.join s.first v (chip p).bound
  refine ⟨(steps z 14).trim (Nat.le_refl _) (check p q u),s.again ?_⟩
  intro i l
  change i+23<28 at l
  exact h.clear i (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four
