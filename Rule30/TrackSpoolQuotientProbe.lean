import Rule30.TrackSpoolQuotientProgram

/-!
A one-tick physical read available on ad and ae. The later read below uses the switchable ag and ai probe every eighteen operations. At a lane-a port j the untimed state zero
has a low at j, and all seven delayed arrivals have a high. The ad
and ae plates carry 10 and 11 respectively at j−2,j−1. Rule 30 thus
writes the exact conjunction of a local marker and an equality test
at j−1 one tick later, without observing or comparing arrival times.
-/
namespace Rule30.TrackSpool.Quotient
open LampStop.Octave (Edge Lane Op)
open HiddenFollow.Phase (eff pair)

variable {x : Row} {j : Int} {q : S} {b : Bool}

theorem zero_read (h : Edge x j .a q) : x j=decide (q≠0) := by
  by_cases e : q=0
  · subst q
    have a := h.2.1 0 (by decide)
    rw [show Lane.a.offset 0=0 by rfl,Ruler.origin,Int.natCast_zero,Int.add_zero] at a
    exact a
  have n : ∀i : S,i≠0 → 0<Lane.a.offset i := by decide +kernel
  obtain ⟨r,u,k⟩ := (h.1 0 (n q e)).small
  have t : ∀r : Fin 4,eff r.val=pair (Lane.a.phase+0) → r.val.testBit 0=true := by
    decide +kernel
  have a := u 0 (by decide)
  rw [Ruler.origin,Int.natCast_zero,Int.add_zero,t r k] at a
  rw [a,decide_eq_true e]

theorem probe (h : Edge x j .a q) (l : x (j-2)=true) (m : x (j-1)=(!b)) :
    run x 1 (j-1)=(b && decide (q=0)) := by
  change localRule (x (j-1-1)) (x (j-1)) (x (j-1+1))=_
  rw [localRule,show j-1-1=j-2 by omega,l,m,show j-1+1=j by omega,zero_read h]
  cases b <;> by_cases e : q=0 <;> simp [e]

def read (x : Row) (j : Int) : Nat → Tape
  | 0 => []
  | n+1 => run x 28479 (j-9796) :: read (run x 63936) (j-22032) n

theorem positions (x : Row) (j : Int) (n k : Nat) (r : k<n) :
    (read x j n)[k]?=some (run x (63936*k+28479) (j-22032*↑k-9796)) := by
  induction n generalizing x j k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [read]
    | succ k =>
      rw [read,List.getElem?_cons_succ,ih _ _ _ (by omega),←run_add,
        show 63936+(63936*k+28479)=63936*(k+1)+28479 by omega,
        show j-22032-22032*↑k-9796=j-22032*↑(k+1:Nat)-9796 by omega]

end Rule30.TrackSpool.Quotient
