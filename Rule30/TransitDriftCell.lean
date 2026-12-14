import Rule30.TransitDriftGlider

/-!
Any periodically clocked walk moving only right and holding, with
at least one move and one hold per period, sees each bit infinitely
often. No distribution or randomness hypothesis is needed.
-/
namespace Rule30.Transit.Drift

structure Rising (r : Nat → Int) (p : Nat) (d : Int) : Prop extends Route r p d where
  moves : 0<d
  right : ∀ t, r t≤r (t+1)

namespace Rising
variable {r : Nat → Int} {p : Nat} {d a : Int} {T : Nat} {x : Row}

theorem straight (b : Int) (lo : 0<d) (hi : d<p) :
    Rising (ray b p d) p d := by
  refine ⟨line b (by omega) hi,lo,?_⟩
  intro t
  apply Int.ediv_le_ediv (by omega : 0<(p:Int))
  rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
  omega

variable (h : Rising r p d)
include h

theorem rightLow (g : ∀ t≥T, run x t (r t)=false) (t : Nat) (u : T≤t) :
    run x t (r t+1)=false := by
  by_cases v : run x t (r t+1)=false
  · exact v
  have same (m : Nat) : r (t+m)=r t ∧ run x (t+m) (r t+1)=true := by
    induction m with
    | zero => exact ⟨rfl,Bool.eq_not_of_ne v⟩
    | succ m ih =>
      have b := g (t+m) (by omega)
      rw [ih.1] at b
      have z : run x (t+m+1) (r t+1)=true := by
        rw [run,step,localRule,Int.add_sub_cancel,b,ih.2]
        rfl
      have q := g (t+m+1) (by omega)
      have f := h.steps (t+m)
      have w := h.right (t+m)
      refine ⟨?_,z⟩
      rw [←Nat.add_assoc]
      by_cases e : r (t+m+1)=r t+1
      · rw [e,z] at q;contradiction
      omega
  have b := (same p).1
  rw [h.returns] at b
  have := h.moves
  omega

theorem leftHigh (g : ∀ t≥T, run x t (r t)=true) (t : Nat) (u : T≤t) :
    run x t (r t-1)=run x (t+p) (r (t+p)-1) := by
  have flipped (s : Nat) (v : T≤s) :
      run x (s+1) (r s)=(!run x s (r s-1)) := by
    rw [run,step,localRule,g s v]
    simp
  by_cases z : run x t (r t-1)=run x (t+p) (r (t+p)-1)
  · exact z
  have moving (k : Nat) : r (t+k)=r t+k ∧
      run x (t+k) (r (t+k)-1)≠run x (t+k+p) (r (t+k+p)-1) := by
    induction k with
    | zero => simpa using z
    | succ k ih =>
      let s := t+k
      have e : r (s+1)=r s+1 := by
        by_cases v : r (s+1)=r s
        · have a := g (s+1) (by unfold s;omega)
          have b := g (s+p+1) (by unfold s;omega)
          rw [v,flipped _ (by unfold s;omega)] at a
          rw [show r (s+p+1)=r (s+p) by
            rw [show s+p+1=s+1+p by omega,h.returns,h.returns,v],
            flipped _ (by unfold s;omega)] at b
          exact False.elim (ih.2 (Bool.not_inj (a.trans b.symm)))
        have := h.steps s
        have := h.right s
        omega
      rw [←Nat.add_assoc]
      change r (s+1)=_ ∧ run x (s+1) _ ≠ run x (s+1+p) _
      have f : r s=r t+k := ih.1
      refine ⟨by rw [e,f];omega,?_⟩
      rw [show s+1+p=s+p+1 by omega,show r (s+p+1)=r (s+p)+1 by
        rw [show s+p+1=s+1+p by omega,h.returns,h.returns,e];omega,
        e,Int.add_sub_cancel,Int.add_sub_cancel,
        flipped _ (by unfold s;omega),flipped _ (by unfold s;omega)]
      exact fun a => ih.2 (Bool.not_inj a)
  have b := (moving p).1
  rw [h.returns] at b
  have := h.west
  omega

theorem both (e : Center.Edge x a) (b : Bool) (T : Nat) :
    ∃ t≥T, run x t (r t)=b := by
  apply Classical.byContradiction
  intro z
  have f (t : Nat) (v : T≤t) : run x t (r t)=(!b) :=
    Bool.eq_not_of_ne (fun g => z ⟨t,v,g⟩)
  cases b
  · apply (h.toRoute.shift (-1)).aperiodic e T h.positive
    intro t u
    dsimp only [sides]
    rw [show r (t+p)+ -1+1=r (t+p) by omega,show r t+ -1+1=r t by omega,
      f _ (by omega),f _ u]
    rw [show r (t+p)+ -1=r (t+p)-1 by omega,
      show r t+ -1=r t-1 by omega,h.leftHigh f _ u]
  apply h.toRoute.aperiodic e T h.positive
  intro t u
  rw [sides,sides,f _ (by omega),f _ u,h.rightLow f _ (by omega),h.rightLow f _ u]

theorem switches (e : Center.Edge x a) (b : Bool) (T : Nat) :
    ∃ t≥T, run x t (r t)=b ∧ run x (t+1) (r (t+1))=(!b) := by
  obtain ⟨s,f,g⟩ := h.both e b T
  obtain ⟨u,v,w⟩ := h.both e (!b) s
  apply Classical.byContradiction
  intro z
  have holds (k : Nat) : run x (s+k) (r (s+k))=b := by
    induction k with
    | zero => exact g
    | succ k ih =>
      by_cases c : run x (s+k+1) (r (s+k+1))=(!b)
      · exact False.elim (z ⟨s+k,by omega,ih,c⟩)
      rw [←Nat.add_assoc]
      simpa using Bool.eq_not_of_ne c
  have c := holds (u-s)
  rw [Nat.add_sub_of_le v,w] at c
  cases b <;> contradiction

end Rising
end Rule30.Transit.Drift
