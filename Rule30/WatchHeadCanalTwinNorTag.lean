import Rule30.WatchHeadCanalTwinNorResult

import Rule30.WatchHeadCanalMeterThirteenLinkClock

/-! Keep all intermediate rows certified by the NOR checker. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
open Rule30.CyclicScan.Twin (Bits)
open TwinGate.Rail (closes)
open Meter.Thirteen
set_option Elab.async false

def horizon (z : Bits) := if accepts z then 78 else 48
def stage (z : Bits) (t : Nat) :=
  ((initial z.1 z.2 :: passage z.1 z.2)[t]?).getD (initial z.1 z.2)

variable {x : Row} {z : Bits} {i : Nat}

theorem checked (z : Bits) :
    (check 11 (initial z.1 z.2) (passage z.1 z.2)=true ∨
     closes 11 (initial z.1 z.2) (passage z.1 z.2)=true) ∧
    (passage z.1 z.2).length=horizon z := by
  cases e : accepts z
  · have a := checkedOff z.1 z.2 e
    exact ⟨Or.inr a.1,by rw [horizon,e];exact a.2⟩
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> first | contradiction | exact ⟨Or.inl checkedOn.1,checkedOn.2⟩

theorem walk {t : Nat} {d dummy : Stage} {ds : List Stage}
    (h : Lower x 0 t) (q : d.holds x 0)
    (a : check t d ds=true ∨ closes t d ds=true) (u : i≤ds.length) :
    Lower (run x i) 0 (t+i) ∧
    (((d :: ds)[i]?).getD dummy).holds (run x i) 0 := by
  induction i generalizing t x d ds with
  | zero => exact ⟨h,q⟩
  | succ i ih =>
    cases ds with
    | nil => simp at u
    | cons e es =>
      simp only [check,closes,Bool.and_eq_true,←and_or_left] at a
      obtain ⟨_,f,g⟩ := Stage.advance h q a.1
      rw [show i+1=1+i by omega,run_add,←Nat.add_assoc,show 1+i=i+1 by omega]
      exact ih f g a.2 (by simpa using u)

theorem frame (h : Ready x 0 z) (l : i≤horizon z) :
    Lower (run x i) 0 (11+i) ∧ (stage z i).holds (run x i) 0 :=
  walk h.1 h.initialized (checked z).1 (by rwa [(checked z).2])

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Tag
