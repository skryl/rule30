import Rule30.ForwardLoomBobbinStripeLayout

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

variable {w : Word} {j : Nat}

theorem Nearest.found (g : Nearest w j) : Event (board w) j := by
  intro i l
  have a := inside g.1
  have u : station j≤pos j := by rw [atStation];omega
  rw [board,if_pos (by omega),layer,modelAt _ _ l]
  by_cases v : i=pos j
  · subst i
    rw [address,g.2.2]
    simp
  rw [decide_eq_false v]
  by_cases p : i=pos (select i)
  · have b : select i<j := by
      rcases Nat.lt_trichotomy (select i) j with h|h|h
      · exact h
      · exact (v (p.trans (congrArg pos h))).elim
      have s := separated _ _ h
      omega
    have c := g.1
    rw [present,g.2.1 _ b,decide_eq_false (by omega : select i≠sentinel w)]
    simp
  rw [decide_eq_false p,Bool.false_and]

theorem Nearest.unique {k : Nat} (a : Nearest w j) (b : Nearest w k) : j=k := by
  have h {u v : Nat} (s : Nearest w u) (r : Nearest w v) : ¬u<v := by
    intro e
    have z := s.2.2
    have f := r.1
    rw [present,r.2.1 u e,decide_eq_false (by omega : u≠sentinel w)] at z
    contradiction
  exact Nat.le_antisymm (Nat.le_of_not_lt (h b a)) (Nat.le_of_not_lt (h a b))

theorem alarm (w : Word) :
    rings (board w) ↔ ∃j,Nearest w j ∧ j%5=3 := by
  constructor
  · obtain ⟨j,h⟩ := nearest w
    exact fun q => ⟨j,h,h.found.answer.mp q⟩
  rintro ⟨j,h,e⟩
  exact h.found.answer.mpr e

theorem Nearest.ordered (h : Nearest w j) (a : j%5=3) :
    First (board w) 0 (7488+11739*(j/5)) ∧
    Pulse (run (board w) (7488+11739*(j/5))) 0 := by
  rw [←dateOf j a]
  exact h.found.here a

theorem Nearest.quiet (h : Nearest w j) (a : j%5≠3) : Stripe.quiet (board w) :=
  h.found.silent a

theorem alarm_iff (x : Row) : rings x ↔ ∃t,Watched.alarm.fires (run x t) := by
  simp only [rings,atZero]

end Rule30.ForwardLoom.Bobbin.Stripe
