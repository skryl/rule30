import Rule30.TrackSpoolSpindleWatchFourForever

/-!
One fresh control five sites west of the four-state input.
All eight triples remain distinct in the 14-cell output. Its
first twelve cells are a standard port for another operation.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Third
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 52000
set_option maxHeartbeats 70000000
set_option Elab.async false

def plate (c : Bool) : Part := ⟨29,18,if c then 0x1fc6f2cf else 0x1ec6f2cf,
  by decide,by cases c <;> decide⟩
def record (q : State) (c : Bool) : Nat :=
  match q with
  | 0 => if c then 0x600 else 0xc00
  | 1 => if c then 0x2c00 else 0x2600
  | 2 => if c then 0x1300 else 0x2300
  | _ => if c then 0x2b00 else 0xb00
def result (q : State) (c : Bool) := lookup (if c then 0x9c else 0x93) q
def rotate : Op := lookup 0x39
def target (a b c : Bool) := b ^^ (!a && c)
def Triple (z : Row) (j : Int) (q : State) (c : Bool) :=
  Strip z j 14 (record q c)

theorem facts :
    (∀q : State,∀c : Bool,
      record q c<16384 ∧ record q c%4096=word (result q c) ∧
      (∀r : State,∀d : Bool,record q c=record r d → q=r ∧ c=d)) ∧
    (∀a b c : Bool,rotate (result (state a b) c)=state a (target a b c)) ∧
    (∀c : Bool,(plate c).code.testBit 24=c) := by
  decide +kernel

theorem check : ∀c : Bool,∀q : State,∀u : Fin 512,
    advance (2^29*(4096*u.val+word q)+(plate c).code) 18%16384=record q c := by
  decide +kernel

variable {z : Row} {j : Int} {c : Bool} {q : State} {ps : List Part}

theorem Triple.port (h : Triple z j q c) : Port z j (result q c) :=
  h.trim (by decide) (facts.1 q c).2.1

theorem step (h : Port z j q) (p : Strip z (j-29) 29 (plate c).code) :
    Triple (frame z 18) (j-29) q c := by
  obtain ⟨u,g⟩ := Burst.room h (readout q).1 9
  have m := HiddenTile.Pace.join p g (plate c).bound
  exact (steps m 18).trim (Nat.le_refl _) (check c q u)

theorem issue (h : Port z j q) (s : StripPlan.Ready z j (plate c::ps)) :
    z (j-5)=c ∧ Triple (frame z 18) (j-29) q c ∧
    StripPlan.Ready (frame z 18) (j-29) ps := by
  have p : Strip z (j-29) 29 (plate c).code := s.first
  refine ⟨?_,step h p,s.again ?_⟩
  · rw [show j-5=j-29+↑(24:Nat) by omega,p 24 (by decide),facts.2.2]
  intro i l
  change i+29<36 at l
  exact h.clear i (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four.Third
