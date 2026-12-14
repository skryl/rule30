import Rule30.WatchUnary

/-!
Four new copies of a seven-cell block cannot appear in one pass.
The successive finite tables retain only prefixes with one more
matching block, always allowing every value in the next seven cells.
-/
namespace Rule30.Watched.Control.Edge

private def even : List Nat := [0,2,4,6,8,10,12,14]
private def oneMore : List Nat :=
  [18,82,210,338,466,530,594,722,850,978,1042,1106,1234,1362,1490,1554,1618,1746,1874,2002]
private def twoMore : List Nat :=
  [32786,98322,163858,229394,29266,45650,62034,94802,111186,127570,
   160338,176722,193106,225874,242258,258642]
private def threeMore : List Nat :=
  [2093650,3142226,7336530,10482258,11530834,15725138,18870866,19919442,
   24113746,27259474,28308050,32502354]

private def test (b q : Nat) (s t : List Nat) : Bool :=
  s.all fun i => (List.range 128).all fun k =>
    let z := i + 2^(b+4)*k
    z%128==50 || pass z%2^(b+7)!=q || t.contains z

private theorem extra {x b q : Nat} {s t : List Nat}
    (ok : test b q s t=true) (v : x%128≠50)
    (a : x%2^(b+4)∈s) (e : pass x%2^(b+7)=q) :
    x%2^(b+7+4)∈t := by
  have f := List.all_eq_true.mp (List.all_eq_true.mp ok _ a)
    ((x/2^(b+4))%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have l := Nat.mod_add_div (x%(2^(b+4)*2^7)) (2^(b+4))
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,←Nat.pow_add,
      show b+4+7=b+7+4 by omega] at l
  dsimp only at f
  change x%2^(b+4)+2^(b+4)*(x/2^(b+4)%128)=x%2^(b+7+4) at l
  rw [l,show x%2^(b+7+4)%128=x%128 by
    rw [show b+7+4=7+(b+4) by omega,Nat.pow_add];exact Nat.mod_mul_right_mod _ _ _,
    ←show pass x%2^(b+7)=pass (x%2^(b+7+4))%2^(b+7) from (act_match 3 (initial x (b+7+3+1))).clip] at f
  simpa [e,v] using f

set_option maxHeartbeats 3000000 in
private theorem checks : test 0 (packed 1 0) even oneMore=true ∧
    test 7 (packed 2 0) oneMore twoMore=true ∧
    test 14 (packed 3 0) twoMore threeMore=true ∧
    test 21 (packed 4 0) threeMore []=true := by decide +kernel

theorem bound {x : Nat} (v : x%128≠50) (h : x.testBit 0=false) :
    pass x%2^28 ≠ packed 4 0 := by
  have a : x%2^(0+4)∈even := by
    have t : ∀i:Fin 16,i.val.testBit 0=false → i.val∈even := by decide +kernel
    exact t ⟨_,Nat.mod_lt _ (by decide)⟩ ((initial x 4 0 (by decide)).symm.trans h)
  intro e
  have b := extra checks.1 v a (by simp [packed,block] at e ⊢;omega)
  have c := extra checks.2.1 v b (by simp [packed,block] at e ⊢;omega)
  have d := extra checks.2.2.1 v c (by simp [packed,block] at e ⊢;omega)
  exact List.not_mem_nil (extra checks.2.2.2 v d e)

end Rule30.Watched.Control.Edge
