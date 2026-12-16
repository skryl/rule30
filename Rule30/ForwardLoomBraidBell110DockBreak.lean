import Rule30.ForwardLoomBraidBell110DockWord

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

/-- One diagnostic change, after n complete laps. -/
def reset (x : Row) (n : Nat) (v : Bool) := edit (run x (period*n)) (-1) v
def switched (x : Row) (n : Nat) (v : Bool) (t : Nat) :=
  if t<period*n then run x t sensor else run (reset x n v) (t-period*n) sensor

variable {x : Row} {d : Bool}

theorem Raw.restart (h : Raw x d) (n : Nat) (v : Bool) : Raw (reset x n v) v :=
  (h.forever n).1.set v

theorem Raw.changed (h : Raw x d) (n : Nat) (v : Bool) (t : Nat) :
    switched x n v t≠rhythm t ↔
    t%period=1331 ∧ (if t<period*n then d else v)=false := by
  rw [switched]
  split
  · exact h.difference _
  rename_i g
  have e : (t-period*n)%period=t%period := by unfold period at *;omega
  have a : rhythm (t-period*n)=rhythm t := by rw [rhythm,rhythm,e]
  rw [←a,(h.restart _ _).difference,e]

theorem Raw.starts (h : Raw x d) (a : Absent) (n : Nat) (v : Bool) (t : Nat) :
    Matches (switched x n v) t ↔
    t%period=1321 ∧ (if t<period*n then d else v)=false := by
  by_cases p : t<period*n
  · have e : Matches (switched x n v) t ↔ mark x t := by
      apply forall_congr'
      intro j
      change switched x n v (t+j.val)=_ ↔ run x (t+j.val) sensor=_
      rw [switched]
      split
      · rfl
      rename_i g
      have b : (t+j.val-period*n)%period=(t+j.val)%period := by unfold period at *;omega
      have c : (t+j.val)%period≠1331 := by unfold period at *;omega
      rw [(h.restart _ _).trace,h.trace,b,if_neg c,if_neg c,rhythm,rhythm,b]
    rw [e,h.detector a,if_pos p]
  have e : Matches (switched x n v) t ↔ mark (reset x n v) (t-period*n) := by
    apply forall_congr'
    intro j
    change switched x n v (t+j.val)=_ ↔ run (reset x n v) (t-period*n+j.val) sensor=_
    rw [switched,if_neg (by omega),show t+j.val-period*n=t-period*n+j.val by omega]
  rw [e,(h.restart _ _).detector a,if_neg p]
  rw [show (t-period*n)%period=t%period by unfold period at *;omega]

theorem first (east : Row) (n : Nat) :
    let z := switched (board true east) n false
    (∀t,t<period*n+1331 → z t=rhythm t) ∧
    rhythm (period*n+1331)=true ∧ z (period*n+1331)=false := by
  have h := starts true east
  refine ⟨?_,high n,?_⟩
  · intro t g
    apply Decidable.byContradiction
    intro u
    obtain ⟨p,q⟩ := (h.changed n false t).mp u
    split at q
    · contradiction
    unfold period at *
    omega
  have a := (h.changed n false (period*n+1331)).mpr
    ⟨by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 1331<period)],if_neg (by omega)⟩
  rw [high] at a
  exact Bool.eq_false_iff.mpr a

end Rule30.ForwardLoom.Braid.Bell110Dock
