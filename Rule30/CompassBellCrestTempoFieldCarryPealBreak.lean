import Rule30.CompassBellCrestTempoFieldCarryPealInput

/-! The first raw disagreement is exactly the first lost period,
tested by two bits on one stationary column 447663 ticks apart. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur


def probe := Rule30.HiddenTile.Oak.station
def sample (x : Row) (t : Nat) := run x t probe
def regular (x : Row) := ∀i,sample x (i+447663)=sample x i
def lost (x : Row) (t : Nat) := 447663≤t ∧ sample x t≠sample x (t-447663)
def firstLoss (x : Row) (t : Nat) := lost x t ∧ ∀i<t,¬lost x i
def onset (n : Nat) := 447663*n+738907
def alert (n : Nat) := 447663*n+786624
def contact (n : Nat) := 447663*n+747206

variable {w : Word} {x : Row} {n i t : Nat}

theorem cadence : regular quiet :=
  fun i => Chime.clock [] false i (by simp)

theorem regular.safe (h : regular x) (t : Nat) : ¬lost x t := by
  rintro ⟨g,r⟩
  exact r (by rw [←h (t-447663),Nat.sub_add_cancel g])

theorem beat (f : FirstAt x quiet probe t) (g : 447663≤t) : firstLoss x t := by
  constructor
  · have r := cadence (t-447663)
    rw [Nat.sub_add_cancel g] at r
    exact ⟨g,fun e => f.different ((e.trans (f.before _ (by omega))).trans r.symm)⟩
  intro i l
  rintro ⟨h,v⟩
  apply v
  have r := cadence (i-447663)
  rw [Nat.sub_add_cancel h] at r
  exact (f.before _ l).trans (r.trans (f.before _ (by omega)).symm)

theorem unique (h : firstLoss x t) (g : firstLoss x i) : t=i := by
  rcases Nat.lt_trichotomy t i with l|l|l
  · exact False.elim (g.2 _ l h.1)
  · exact l
  exact False.elim (h.2 _ l g.1)

theorem Start.disruption (h : Start w n) : FirstAt (seed w) quiet probe (onset n) := by
  rw [show onset n=eta (atTurn n) by unfold eta atTurn onset period;omega]
  exact arrival h.before h.changed false (by unfold atTurn;omega)

theorem Start.loss (h : Start w n) : firstLoss (seed w) (onset n) :=
  beat h.disruption (by unfold onset;omega)

theorem timing (n : Nat) :
    contact n=onset n+8299 ∧ alert n=onset n+47717 ∧
      contact n=period*atTurn n+1101 ∧ alert n=Chime.finish (atTurn n) := by
  unfold contact onset alert period atTurn Chime.finish
  unfold period
  omega

theorem breaks (w : Word) (t : Nat) :
    firstLoss (seed w) t ↔ ∃n,Start w n ∧ t=onset n := by
  constructor
  · intro r
    by_cases p : ∃n,Start w n
    · obtain ⟨n,h⟩ := p
      exact ⟨n,h,unique r h.loss⟩
    rw [constant p] at r
    exact False.elim (cadence.safe _ r.1)
  rintro ⟨n,h,rfl⟩
  exact h.loss

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
