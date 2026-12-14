import Rule30.RecurrentBoard

/-!
At any checkpoint every gate fires again. Mark any subset of the
computed outputs for comparison. Each local response selects between
its own two command sites using its own gate output, independently
of all comparison choices at the other addresses.
-/
namespace Rule30.Recurrent.Line

def marked (n : Nat) (e : Nat → Bool) (j : Int) : Bool :=
  (List.range (n+1)).any (fun i => e i && decide (j = address i+4))

def compare (x : Row) (n : Nat) (e : Nat → Bool) : Row := fun j =>
  run x 4 j ^^ marked n e j

theorem none (x : Row) (n : Nat) : compare x n (fun _ => false) = run x 4 := by
  funext j
  have off : marked n (fun _ => false) j = false := by
    apply Bool.eq_false_iff.mpr
    simp [marked,List.any_eq_true]
  rw [compare,off,Bool.xor_false]

theorem isolated (e : Nat → Bool) (n i : Nat) (le : i ≤ n)
    (j : Int) (lo : -688 ≤ j) (hi : j ≤ 352) :
    marked n e (j-19*(epoch i:Int)) = (e i && decide (j = 72)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [marked,List.any_eq_true,List.mem_range,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨k,_,u,v⟩
    have eq : k = i := by
      rcases Nat.lt_trichotomy k i with lt|eq|gt
      · have a := apart_address lt; unfold address at *; omega
      · exact eq
      · have a := apart_address gt; unfold address at *; omega
    rw [eq] at u v
    exact ⟨u,by unfold address at v; omega⟩
  · rintro ⟨u,rfl⟩
    exact ⟨i,by omega,u,by unfold address;omega⟩

theorem local_compare (qs : List Instruction) (a b : Bool) (e : Nat → Bool)
    (n i : Nat) (le : i ≤ n) (j : Int) (lo : -688 ≤ j) (hi : j ≤ 352) :
    compare (board qs a b n) n e (j-19*(epoch i:Int)) =
      Far.emit (stage sparse qs a b i) (e i) j := by
  have u : run (board qs a b n) 4 (j-19*(epoch i:Int)) =
      run (stage sparse qs a b i) 4 j := by
    rw [← translate]
    exact light_cone (fun k low _ => same qs a b n i le k (by omega))
  rw [compare,u,isolated e n i le j lo hi]
  cases e i <;> by_cases eq : j = 72 <;> simp [Far.emit,probe,toggle,eq]

/-- Every earlier address can be reread and its selector tested.
No source patch depends on the checkpoint n. -/
theorem parallel (qs : List Instruction) (a b : Bool) (e : Nat → Bool)
    (n i : Nat) (le : i ≤ n) :
    let y := compare (board qs a b n) n e
    y (address i+4) = (result a b qs i ^^ e i) ∧
    run y 520 (address i-236) = choose (letter qs i) (result a b qs i ^^ e i) := by
  have r := (issue sparse qs a b i).routed (e i)
  dsimp only
  rw [show address i+4 = 72-19*(epoch i:Int) by unfold address;omega,
    local_compare qs a b e n i le 72 (by decide) (by decide),
    show address i-236 = -168-19*(epoch i:Int) by unfold address;omega,
    ← translate]
  refine ⟨r.1,?_⟩
  rw [← r.2]
  exact light_cone (fun j lo hi => local_compare qs a b e n i le j (by omega) (by omega))

theorem board_outputs (qs : List Instruction) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    run (board qs a b n) 4 (address i+4) = result a b qs i ∧
    run (board qs a b n) 524 (address i-236) = result a b qs (i+1) := by
  have r := parallel qs a b (fun _ => false) n i le
  dsimp only at r
  rw [none,← run_add,Bool.xor_false] at r
  exact r

/-- Each old gate's later response equals the independently archived
selector at the following address in the same snapshot. -/
theorem link (qs : List Instruction) (a b : Bool) (n i : Nat) (lt : i < n) :
    run (board qs a b n) 524 (address i-236) =
      run (board qs a b n) 4 (address (i+1)+4) :=
  (board_outputs _ _ _ _ _ (by omega : i ≤ n)).2.trans (board_outputs _ _ _ _ _ lt).1.symm

end Rule30.Recurrent.Line
