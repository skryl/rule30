import Rule30.CouplerStripeRiseSeekCut

/-! The first high at the first pin makes the comparison
choose this rank. A second low pin makes the first visit one
site deeper, giving a report. A lone high at the second pin
instead falls in a gap and prevents every report. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m n e : Nat} {x : Row} {i j : Int} {u z : Bool}

theorem difference (f : e≤1) (v : j< -14) (d : Diff x (right seed e) j) :
    Mismatch (row x e) 0 1 j := by
  refine ⟨v,?_⟩
  have g := d.later (wait e)
  rw [←Switch.Register.add,show e+wait e=tick 1 by unfold wait tick;omega] at g
  rw [show frame (row x e) 0=row x e by simp [frame,tick]]
  exact g

theorem high (p : Pins x i e true z) (h : Setup m i e) (l : 0<m) (g : Pivot.Edge x)
    (n : Nat) : Report x n ↔ n=m ∧ z=false := by
  have a := h.rank.depth
  have d : Diff x (right seed e) i :=
    ⟨p.head,by rw [p.first,low h.phase (by omega)];decide⟩
  have w := difference h.phase (by omega) d
  rw [Report,align p h,test (ready p h g) w]
  have v : Visit (row x e) (tick (start m)) (i-1) ↔ z=false := by
    have c : right (row x e) (tick (start m))=right x (beat m e true 20) := by
      rw [track,(clocks m).1,(date h l true 20).2]
    have j := (second p h true 20)
    rw [←c] at j
    constructor
    · intro q
      have := (j.mp q.first).2
      cases z with
      | false => rfl
      | true => exact False.elim (this rfl)
    intro y
    exact observed (ready p h g) (pos m).1 (j.mpr ⟨rfl,by rw [y];decide⟩)
  constructor
  · rintro ⟨q,t⟩
    have c := q.only h.rank
    exact ⟨c,v.mp (by rwa [←c])⟩
  rintro ⟨rfl,k⟩
  exact ⟨h.rank,v.mpr k⟩

theorem middle (p : Pins x i e false true) (h : Setup m i e) (g : Pivot.Edge x)
    (n : Nat) : ¬Report x n := by
  have a := h.rank.depth
  have d : Diff x (right seed e) (i-1) := by
    refine ⟨?_,by rw [p.second,low h.phase (by omega)];decide⟩
    rw [Int.sub_add_cancel]
    intro j l
    by_cases r : j=i
    · rw [r,p.first,low h.phase (by omega)]
    exact p.head j (by omega)
  rw [Report,align p h]
  exact silence (ready p h g) (difference h.phase (by omega) d) h.gap.missing n

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
