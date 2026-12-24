import Rule30.CounterBranchRelayOutcomes

/-! Both addresses are selected by literal stored results. For each decision, changing the full eastern half-line beyond the decisive bit leaves its address forced. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem prior (q r s a b c : Bool) :
    Agree 0 (ray (input q r s) 2) (ray (input a b c) 2) := by
  have z : Agree (-2) (input q r s) (input a b c) :=
    fun i l => fixed _ _ _ _ _ _ i (by omega) (by omega) (by omega)
  have pair : ∀u v w : Bool,
      ray (input u v w) 2 (-1)=false ∧ ray (input u v w) 2 0=false := by decide +kernel
  intro i h
  by_cases g : i≤ -2
  · exact z.after _ _ g
  rcases (show i= -1 ∨ i=0 by omega) with e|e
  · rw [e,(pair q r s).1,(pair a b c).1]
  rw [e,(pair q r s).2,(pair a b c).2]

theorem slotBefore {x : Row} {p u : Nat} {i : Int} (g : Slot (ray x u) p i) :
    Slot x p i := by
  obtain ⟨n,h⟩ := g
  exact ⟨u+n,by rw [Carrier.add];exact h⟩

theorem chooseFirst (y : Row) (g : Agree 0 (ray (input false false false) 2) y) :
    Slot y 6 (lower (y 1)) := by
  let a := y 1
  have f : Agree 1 (ray (input a a false) 2) y := by
    intro i l
    by_cases b : i=1
    · rw [b,first,Bool.and_self]
    exact (prior a a false false false false _ (by omega)).trans (g i (by omega))
  have path := ((result a a).1 false).near
  rw [Bool.and_self] at path
  have z := f.after (time-2)
  rw [←Carrier.add,Nat.add_sub_of_le (by decide : 2≤time)] at z
  exact slotBefore (path.slot z)

theorem chooseSecond (y : Row) (g :
    Agree 1576 (ray (input true true false) (time+6)) y) :
    Slot y 12 (upper true (y 1577)) := by
  let s := y 1577
  have h := (result true true).1 s
  have p : Agree 1576 (ray (input true true s) (time+6))
      (ray (input true true false) (time+6)) := by
    have a := (result true true).2.after 6
    rw [←Carrier.add,←Carrier.add] at a
    cases e : s
    · exact fun _ _ => rfl
    exact fun i l => (a i l).symm
  have f : Agree 1577 (ray (input true true s) (time+6)) y := by
    intro i l
    by_cases b : i=1577
    · rw [b,h.selected rfl]
    exact (p i (by omega)).trans (g i (by omega))
  have path := h.route rfl
  have z := f.after 6
  rw [←Carrier.add, Nat.add_assoc,Carrier.add] at z
  have same : Agree 1577 (ray (input true true s) time) (ray y 6) := by
    intro i l
    have j := path.lt
    exact (path.rail.before _ (by omega)).symm.trans (z i l)
  exact slotBefore (path.slot same)

end Rule30.CounterBranch.Relay
