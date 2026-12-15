import Rule30.HiddenTileIvyWait

/-! The pair of initial tapes 1 and 11 uses the same cyclic
instructions. The full tape never exhausts. A veto at any copy
can be followed by arbitrarily many successful writes before
the first empty report. -/
namespace Rule30.HiddenTile.Ivy.Fifo.Reserve
open Twig (Strike input state)

variable {x : Row} {n k d j : Nat}

theorem fullStep (n k : Nat) : state (feed (program n)) 0 (input [true,true]) k≠0 := by
  rw [stateAt (longUnary n).fits,long,full]
  split <;> decide

theorem afterVeto (g : Loaded x (program n) [true,true]) (a : k%(n+2)<n)
    (v : Strike d j) (t : Nat) :
    emptyAt (veto x k d j) 0 t ↔
      ∃q,t=anchor q+65 ∧ k+1+(n-k%(n+2))≤q := by
  rw [Ready.editedEmpty g (alive g k) v]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  rcases Nat.lt_trichotomy q k with b|rfl|b
  · rw [updated,if_pos b]
    exact iff_of_false (fullStep _ _) (by omega)
  · rw [updated,if_neg (by omega),if_pos rfl,stateAt (longUnary n).fits,copy a]
    exact iff_of_false (by decide) (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
  rw [revised.code (guarded n) (longUnary n).fits,future a,single]
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

theorem unchanged (g : Loaded x (program n) [true,true]) :
    Cyclic (run x) 0 (period*(n+2)) ∧ (∀t,¬emptyAt (run x) 0 t) :=
  ⟨g.continuous (longUnary _) (runs _),
    fun t e => runs _ ((g.halts (longUnary n).fits).mp ⟨t,e⟩)⟩

theorem exhaustion (g : Loaded x (program n) [true]) (t : Nat) :
    emptyAt (run x) 0 t ↔ ∃q,t=anchor q+65 ∧ n+1≤q := by
  rw [g.exhaustion (shortUnary n).fits]
  apply exists_congr
  intro q
  exact and_congr_right (fun _ => dies n q)

theorem experiment (n : Nat) :
    ∃e : Encoding,(∀w,Loaded (e.row w) (program n) w) ∧
      (let r := run (e.row [true])
       First r (n+2) 24483 ∧ (∀t,emptyAt r 0 t ↔ ∃q,t=anchor q+65 ∧ n+1≤q)) ∧
      (let x := e.row [true,true]
       Cyclic (run x) 0 (period*(n+2)) ∧ (∀t,¬emptyAt (run x) 0 t) ∧
       (∀k,occupied x k) ∧
       ∀k,k%(n+2)<n → ∀d j,Strike d j → ∀t,
       (emptyAt (veto x k d j) 0 t ↔ ∃q,t=anchor q+65 ∧ k+1+(n-k%(n+2))≤q)) := by
  obtain ⟨e,g,_⟩ := installation (program n)
  have a := (g [true]).switch (shortUnary n) (by decide) (dies n)
  rw [show (program n).size=n+2 by rfl,show n+1-(n+2)=0 by omega,Nat.mul_zero,Nat.zero_add] at a
  have h := g [true,true]
  exact ⟨e,g,⟨a,exhaustion (g _)⟩,(unchanged h).1,(unchanged h).2,alive h,
    fun _ b _ _ => afterVeto h b⟩

end Rule30.HiddenTile.Ivy.Fifo.Reserve
