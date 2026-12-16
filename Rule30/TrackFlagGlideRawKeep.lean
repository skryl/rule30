import Rule30.TrackFlagGlideRawMarked

/-! Silent travel can drop a high after a decision has been made.
Every reset and every first positive observation survives. Therefore
the monitor is in the original state at every strobe and emits exactly
the original alarms, including on nonhalting inputs. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {w z : Word} {u i : Nat} {r : Bool}

theorem keep (b : Starts p) (g : signal p ((Queue.code p).row w) u=true)
    (h : u%3=0 ∨ armed (signal p ((Queue.code p).row w)) u=true) :
    picked p ((Queue.code p).row w) u=true := by
  rcases (high p w u).mp g with ⟨v,rfl⟩|⟨v,j,r,l,rfl,_⟩
  · exact shallow b (.reset v) (by decide) g
  by_cases d : j+1≤3
  · exact shallow b (.photo v j r l) d g
  have c : day p v j r%3=if r then 2 else 1 := signs ..
  have f := h.resolve_left (by cases r <;> simp at c <;> omega)
  exact deep l (by omega) g (firstSince l f)

theorem state (b : Starts p) (w : Word) (u : Nat) :
    armed (picked p ((Queue.code p).row w)) u=
    armed (signal p ((Queue.code p).row w)) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [armed,armed,ih]
    split
    · rename_i h
      rw [if_pos (subset h)]
    rename_i h
    split
    · rename_i y
      have e : ¬(u%3=0 ∨ armed (signal p ((Queue.code p).row w)) u=true) :=
        fun q => h (keep b y q)
      rw [not_or] at e
      rw [decide_eq_false e.1,Bool.eq_false_iff.mpr e.2]
    rfl

theorem sameReports (b : Starts p) (w : Word) (u : Nat) :
    fires (picked p ((Queue.code p).row w)) u=
    fires (signal p ((Queue.code p).row w)) u := by
  simp only [fires,state b]
  cases h : armed (signal p ((Queue.code p).row w)) u with
  | false => rfl
  | true =>
    have e : picked p ((Queue.code p).row w) u=signal p ((Queue.code p).row w) u :=
      Bool.eq_iff_iff.mpr ⟨subset,fun y => keep b y (.inr h)⟩
    rw [e]

end Rule30.TrackFlag.Glide.Raw
