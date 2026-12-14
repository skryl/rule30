import Rule30.FetchOrbit

/-!
The pair at tick 129 can be changed independently in the middle
of a computation. The entire infinite row then agrees with an
unedited orbit having those two changed raw input cells.
-/
namespace Rule30.Fetch
open Packet Plan.Packed
open Forward (put)
open Forward.Cert (edited)

theorem previous (s : Bool) (p : Tape) (k : Nat) (d : Pair) :
    eval s (alter p k d) k=eval s p k := by
  have h (i : Nat) (hi : i≤k) : eval s (alter p k d) i=eval s p i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [eval_step,eval_step,ih (by omega),alter,if_neg (by omega)]
  exact h k (Nat.le_refl k)

private theorem held (s : Bool) (p : Tape) (k l i : Nat) (hi : i<458) :
    run (seed s p) (clock k) (index k-458*(↑l+1)+i)=(code (p (l+k))).testBit i :=
  ((orbit s p k).tape l i hi).symm

def replace (r : Row) (j : Int) (a b : Bool) :=
  put (put (run r 129) (j-142) a) (j-74) b

theorem restored (s : Bool) (p : Tape) (k : Nat) (a b : Bool) :
    replace (run (seed s p) (clock k)) (index k) a b=
      run (seed s (alter p k (a,b))) (clock k+129) := by
  let q := alter p k (a,b)
  have z := screen (orbit s q k)
  rw [show eval s q k=eval s p k from previous _ _ _ _,
    show skip q k 0=(a,b) by simp [q,skip,alter],
    show skip q k 1=skip p k 1 by simp [q,skip,alter]] at z
  have y := (edited (edited (screen (orbit s p k)) 645 a) 713 b).replace
    (Nat.le_refl _) (Cert.fresh _ _ _ _ _)
  rw [show index k-787+↑(645:Nat)=index k-142 by omega,
    show index k-787+↑(713:Nat)=index k-74 by omega] at y
  funext j
  by_cases inside : index k-787≤j ∧ j≤index k-74
  · let i := (j-(index k-787)).toNat
    have e := (y i (by unfold i;omega)).symm.trans (z i (by unfold i;omega))
    rw [show index k-787+↑i=j by unfold i;omega] at e
    rw [run_add]
    exact e
  rw [replace,put,if_neg (by omega),put,if_neg (by omega)]
  by_cases upper_bound : index k-74<j
  · rw [← run_add]
    apply light_cone
    intro i lo _
    rw [load,put,if_neg (by unfold index at upper_bound;unfold upper;omega),
      put,if_neg (by unfold index at upper_bound;unfold lower;omega)]
  rw [run_add]
  apply light_cone
  intro i _ hi
  obtain ⟨l,m,lt,e⟩ := locate (i-index k) (by omega)
  have nonzero : l+k≠k := by unfold edge at e;omega
  rw [show i=index k-458*(↑l+1)+m by unfold edge at e;omega,
    held _ _ _ _ _ lt,held _ _ _ _ _ lt,alter,if_neg nonzero]

theorem late_copy (s : Bool) (p : Tape) (k : Nat) (a b : Bool) :
    let r := replace (run (seed s p) (clock k)) (index k) a b
    run r 9 (index k-65)=command (eval s p k) b ∧
    run r 35 (index k-74)=false ∧
    run r 36 (index k-106)=a ∧ run r 36 (index k-73)=b ∧
    run r 183 (index k-146)=pick (a,b) (eval s p k) := by
  intro r
  have h := orbit s (alter p k (a,b)) k
  rw [previous] at h
  have v : skip (alter p k (a,b)) k 0=(a,b) := by simp [skip,alter]
  have z := (overwrite h).2
  have y := (blank_cell h (command (eval s p k) (skip (alter p k (a,b)) k 0).2) (eval s p k)).2
  rw [ordinary_set h,← run_add] at y
  have a₁ := actual h
  have a₂ := incoming (h.next valid)
  rw [v] at z a₁ a₂
  rw [show index k+↑reader.ticks-↑reader.width=index k-146 by
    change index k+312-458=index k-146;omega] at a₂
  unfold r
  rw [restored,run_add]
  simp only [← run_add,Nat.add_assoc] at *
  exact ⟨z,y,a₁.1,a₁.2,a₂⟩

end Rule30.Fetch
