import Rule30.CouplerStripeRiseStopArrival
import Rule30.CouplerStripeRiseStopRepeat

/-! An alarm is an exact tie at the moving record token while
it is still waiting. The interval in the definition describes the
local motion until a strict contact, not a retrospective search. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Waiting (x : Row) (s k : Nat) (a : Bool) (t : Nat) : Prop where
  record : Track.Follow x s k a
  later : s+k<t
  still : ∀v,s+k<v → v<t → ¬Track.Meets x k a v

def Report (x : Row) (t : Nat) :=
  ∃s k a,Waiting x s k a t ∧ Tie x k a t

variable {x : Row} {s t k u : Nat} {a : Bool}

theorem quiet (p : Pivot.Enabled x) (h : Last x (spot k a)) (l : 0<k) (t : Nat) :
    ¬Track.Meets x k a t := by
  intro w
  obtain ⟨v,rfl,g⟩ := Track.source w
  obtain ⟨n,b,rfl⟩ := (Track.exactClock p _).mp g.1
  obtain ⟨i,f⟩ := visit p b
  have v := (strict p g.1 l f).mp w
  have := h.2 i ⟨_,b,f⟩
  omega

theorem noEarlier (p : Pivot.Enabled x) (w : Waiting x (tick s) k a (tick t+k)) :
    Level x s t (spot k a) := by
  intro v j b d h
  have l := (actual p w.record).2.1
  have c : Track.Clock x (tick v) := (Track.exactClock p _).mpr ⟨v,by omega,rfl⟩
  by_cases e : j<spot k a
  · exact False.elim (w.still (tick v+k) (by unfold tick;omega) (by unfold tick;omega)
      ((strict p c (by omega) h).mpr e))
  omega

theorem sound (p : Pivot.Enabled x) (w : Waiting x s k a t) (y : Tie x k a t) :
    Last x (spot k a) := by
  obtain ⟨u,eq,live⟩ := tieFrom y
  subst t
  obtain ⟨clock,l,v⟩ := actual p w.record
  have b := (tie p live.1 (by omega)).mp y
  obtain ⟨n,e,rfl⟩ := (Track.exactClock p _).mp clock
  obtain ⟨m,g,rfl⟩ := (Track.exactClock p _).mp live.1
  have l : n<m := by
    have d := w.later
    unfold Track.index at d
    omega
  exact (terminal p e v b l).mp (noEarlier p w)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
