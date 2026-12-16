import Rule30.WatchHeadCanalMeterVote

/-! The generated operand alone switches the receiver. On every
quiet input the station keeps taking commands forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Vote
open Packet

variable {x : Row} {a b c : Bool} {k : Nat}

theorem Data.prior (h : Data x a b c) (i : Nat) (l : i<2) :
    operand (run x (26*i))=true := by
  have u := (h.frame (j:=26*i) (by omega)).2 4 (by omega)
  exact u.symm.trans (warm a b c ⟨i,l⟩)

theorem Data.waiting (h : Data x a b c) : Waiting (run x) 2 :=
  Meter.waiting (fun _ l => (h.frame l).1) h.prior

theorem Data.arrival (h : Data x a b c) (e : code a b c=true) :
    Arrival (run x 52) := by
  have q := corrected a b c
  rw [if_pos e] at q
  exact ⟨h.finish.1,q ▸ h.finish.2⟩

theorem Data.releases (h : Data x a b c) (e : code a b c=true) :
    Released (run x) 2 :=
  singleRelease (h.arrival e).ready.low h.waiting (run_add _ _)

theorem Data.veto (h : Data x a b c) (e : code a b c=true) :
    Active (restore (run x) 2) :=
  cancel (h.arrival e) (fun _ l => (h.frame (by omega)).1) h.prior

theorem Data.locks (h : Data x a b c) (e : code a b c=false) :
    Locked (run x (52+k)) 0 (12+(52+k)) := by
  induction k with
  | zero =>
    have q := corrected a b c
    rw [if_neg (by simp [e])] at q
    refine ⟨(h.frame (by decide : 52≤52)).1,lastWord a b c,?_,h.finish.2⟩
    rcases q with q|q <;> rw [q] <;> decide
  | succ k ih => exact ih.step.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Vote
