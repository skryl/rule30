import Rule30.Crossing.BankSnapshot

/-!
One fixed initial row. At sweep n there are n+1 disjoint preloaded
packets. The same packets hold routed writes 23 ticks later. Three
ticks after that, the receiver at every address combines its bits.
The active frontier still has the whole infinite program.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Switch (stage state)
open Strip

def clock := Switch.seed true true

theorem congruent (n : Nat) : ∃ k : Nat, slot n = 3*k+n := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨m,r⟩ := mod_three (span (slot n+1))
    refine ⟨k+m,?_⟩
    rw [slot,lag,r,h];omega

theorem phase_slot (n : Nat) : state (true,true) (slot n) = state (true,true) n := by
  obtain ⟨k,h⟩ := congruent n
  rw [h]
  clear h
  induction n with
  | zero => exact (Switch.rotation k).1
  | succ n ih => rw [Nat.add_succ,state,state,ih]

theorem active (n : Nat) :
    Switch.Frame (stage clock (slot n)) (state (true,true) n) := by
  rw [←phase_slot]
  exact (Switch.init true true).all _

theorem growing (n i : Nat) (le : i ≤ n) :
    let s := state (true,true) (i+1)
    Switch.bank (view clock n i 5) true true ∧
    Switch.bank (view clock n i 28) s.1 s.2 ∧
    view clock n i 31 0 = (s.1 ^^ s.2) := by
  have blank : ∀ j : Int, 5 < j → clock j = false := Switch.right true true
  have h := active i
  refine ⟨transfer blank le _ ?_,transfer blank le _ ?_,?_⟩
  · rw [onset];exact h.supply
  · rw [arrival];exact h.step.2
  rw [timing _ blank le _ _ (by decide),later]
  exact (Switch.Frame.early (u:=(state (true,true) (i+1)).1)
    (v:=(state (true,true) (i+1)).2) h.step).2.2

theorem types (k n : Nat) (le : 3*k+2 ≤ n) :
    Switch.bank (view clock n (3*k) 28) false true ∧
    Switch.bank (view clock n (3*k+1) 28) true false ∧
    Switch.bank (view clock n (3*k+2) 28) true true := by
  have a := (growing n (3*k) (by omega)).2.1
  have b := (growing n (3*k+1) (by omega)).2.1
  have c := (growing n (3*k+2) le).2.1
  rw [(Switch.rotation k).2.1] at a
  rw [(Switch.rotation k).2.2] at b
  rw [show 3*k+2+1=3*(k+1) by omega,(Switch.rotation (k+1)).1] at c
  exact ⟨a,b,c⟩

end Rule30.PhaseReader.Memory.Route.Banks
