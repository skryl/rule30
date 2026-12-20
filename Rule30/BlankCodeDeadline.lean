import Rule30.BlankCodePhase

/-!
A preperiod bound uniform over all nonzero seeds with a western
edge. For lag h the first unsettled column is fewer than limit h
places from the edge. Each preceding column costs at most h ticks.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {h u v : Nat} {j : Int}

theorem Matches.extend (s : Matches x h t j) (e : rim x t j=rim x (t+h) j) :
    Matches x h t (j+1) := by
  intro i l
  by_cases a : i<j
  · exact s i a
  rwa [show i=j by omega]

theorem Matches.hit (s : Matches x h t j) (e : rim x t (j-1)=true) :
    Matches x h (t+1) (j+1) := by
  apply s.next.extend
  rw [show t+1+h=t+h+1 by omega,follow,follow,←s (j-1) (by omega),
    ←s (j-2) (by omega),e,Bool.true_or,Bool.true_or]

theorem Matches.keep (s : Matches x h t j) (e : rim x t (j-1)=false)
    (diff : rim x t j≠rim x (t+h) j) :
    rim x (t+1) j≠rim x (t+1+h) j := by
  rw [show t+1+h=t+h+1 by omega,follow,follow,←s (j-1) (by omega),
    ←s (j-2) (by omega),e,Bool.false_or,Bool.false_or]
  cases a : rim x t (j-2) <;> simp [diff]

/-- Either the guard goes high within one period, or it remains low.
In the second case a discrepancy present now persists forever. -/
theorem Matches.settle (p : 0<h) (s : Matches x h t j) (e : Matches x h v (j+1)) :
    Matches x h (t+h) (j+1) := by
  by_cases good : Matches x h (t+h) (j+1)
  · exact good
  have off (u : Nat) (l : t≤u) : rim x u (j-1)=false := by
    have go (n : Nat) : rim x (t+n) (j-1)=false := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases small : n<h
        · cases eq : rim x (t+n) (j-1)
          · rfl
          · exact False.elim (good (((s.later (by omega)).hit eq).later (by omega)))
        rw [show t+n=t+(n-h)+h by omega,←s.later (show t≤t+(n-h) by omega) (j-1)
            (by omega),ih (n-h) (by omega)]
    simpa only [Nat.add_sub_of_le l] using go (u-t)
  have init : rim x t j ≠ rim x (t+h) j :=
    fun eq => good ((s.extend eq).later (by omega))
  have forever (u : Nat) (l : t≤u) : rim x u j≠rim x (u+h) j := by
    induction l with
    | refl => exact init
    | step l ih => exact (s.later l).keep (off _ l) ih
  exact False.elim (forever (t+v) (by omega) (e.later (by omega) _ (by omega)))

theorem ready (a : Center.Edge x b) (p : 0<h) (n : Nat)
    (e : Matches x h v (b+↑n)) : Matches x h (h*n) (b+↑n) := by
  induction n with
  | zero =>
    intro i l
    rw [(edge a _).2 i (by omega),(edge a _).2 i (by omega)]
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc] at e
    rw [Int.natCast_succ,←Int.add_assoc,Nat.mul_succ]
    exact (ih (fun i l => e i (by omega))).settle p e


end Rule30.BlankCode
