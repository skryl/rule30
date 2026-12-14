import Rule30.Crossing.BankGrowth

/-!
Two ordinary runs differing initially at one physical cell.
At every sufficiently late sweep, all chosen preloads agree while
the delivered pairs differ at every chosen destination. The low
values in those preloads can be any list of independently chosen bits.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Switch (Pair)

theorem only_source (u : Bool) (ps : List Pair) :
    board u false ps 4 = false ∧ board u true ps 4 = true ∧
    ∀ i : Int, i ≠ 4 → board u false ps i = board u true ps i := by
  have zero := (init u false (expand 0 ps)).cells
  have one := (init u true (expand 0 ps)).cells
  refine ⟨zero.2,one.2,?_⟩
  intro i hi
  by_cases gt : 5 < i
  · exact ((fixed_tails u false (expand 0 ps)).2 i gt).trans
      ((fixed_tails u true (expand 0 ps)).2 i gt).symm
  rw [board,board,seed,seed]
  split
  · rfl
  have tab : ∀ a : Bool, ∀ j : Fin 6, j.val ≠ 4 →
      (Switch.packet a false).testBit j.val = (Switch.packet a true).testBit j.val :=
    by decide +kernel
  exact tab u ⟨i.toNat,by omega⟩ (by dsimp;omega)

private theorem changed {x y : Row} {s t : Pair}
    (p : Switch.bank x s.1 s.2) (q : Switch.bank y t.1 t.2)
    (ne : phase s ≠ phase t) : x 0 ≠ y 0 ∨ x 4 ≠ y 4 := by
  rw [p.cells.1,q.cells.1,p.cells.2.2.2.2.1,q.cells.2.2.2.2.1]
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> revert ne <;> decide

theorem contrast (u a : Bool) (as : List Bool) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let xs := line as ++ (a,true)::ps
    let x := board u false xs
    let y := board u true xs
    let i := as.length
    Switch.bank (view x n i 5) a true ∧ Switch.bank (view y n i 5) a true ∧
    (view x n i 28 0 ≠ view y n i 28 0 ∨ view x n i 28 4 ≠ view y n i 28 4) := by
  have len : (line as).length=as.length := by simp [line]
  have p := snapshot u false (line as) (a,true) ps n (by omega)
  have q := snapshot u true (line as) (a,true) ps n (by omega)
  rw [len] at p q
  refine ⟨p.1,q.1,changed p.2.1 q.2.1 ?_⟩
  intro e
  have z := (survives (u,false) (u,true) as).mp ((keeps _ _ a).mp e)
  cases u <;> revert z <;> decide

end Rule30.PhaseReader.Memory.Route.Banks
