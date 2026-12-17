import Rule30.PentaTollSwiftBootSparseTree
import Rule30.PentaTollSwiftBootSparseReach
import Rule30.PentaTollSwiftBootSparseReachHeld
import Rule30.PentaTollSwiftBootSparseOracle

/-! Boolean search procedures for the alternating station and the
full held interpreter. For a fixed budget, passing every finite
search is equivalent to one all-time physical return patch. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem Tree.Model.equivalent (m : Tree.Model) (P : Test) (q : Local P)
    (f : ∀s n,m.pass s n=true ↔ P s n) (k : Nat) :
    (∀n,m.examine n k 0 []=true) ↔ ∃s : List Nat,s.length≤k ∧ ∀n,P s n := by
  have d : Down P := by
    intro s i j l v
    exact (f _ _).mp (m.down s i j l ((f _ _).mpr v))
  simp only [Tree.Model.root,f]
  exact fixed d q k

namespace Alternating

def passes (b : Nat) (s : List Nat) (n : Nat) :=
  let x := Solo.Down.control.trial n false (Counter.tail s)
  let w := Solo.Transfer.word 0 b
  (List.range n).all fun i=>
    decide ((Solo.Transfer.pending x 0 w i).head?=some (Solo.seen x (0+i)))

theorem verdict (b : Nat) (s : List Nat) (n : Nat) : passes b s n=true ↔ check b s n := by
  simp only [passes,List.all_eq_true,List.mem_range,decide_eq_true_eq,check,Solo.Transfer.Valid]

def tree (b : Nat) : Tree.Model where
  pass := passes b
  reach := reach
  down := by
    intro s i j l h
    exact (verdict _ _ _).mpr (down b _ i j l ((verdict _ _ _).mp h))
  adapt := by
    intro n s t h
    rw [verdict,verdict]
    exact adapt b h

theorem search (b k : Nat) :
    (∀n,(tree b).examine n k 0 []=true) ↔
      ∃s : List Nat,s.length≤k ∧ Solo.Transfer.Infinite (install s) b := by
  rw [(tree b).equivalent _ (localTest b).locality (verdict b)]
  rw [←criterion, (localTest b).one (down b)]

end Alternating

namespace Held

variable (p : Two.CM.Table) (σ : Two.CM.State) (e : Period)

def tree : Tree.Model where
  pass := test p σ e
  reach := reach e
  down := by
    intro s i j l h
    exact (correct _ _ _ _ _).mpr (down p σ e _ i j l ((correct _ _ _ _ _).mp h))
  adapt := by
    intro n s t h
    rw [correct,correct]
    exact adapt p σ h

theorem search (k : Nat) :
    (∀n,(tree p σ e).examine n k 0 []=true) ↔
      ∃s : List Nat,s.length≤k ∧ Hold.Returns p σ (install e s) := by
  rw [(tree p σ e).equivalent _ (localTest p σ e).locality (correct p σ e)]
  rw [←criterion, (localTest p σ e).one (down p σ e)]

theorem finite (k n : Nat) :
    (tree p σ e).examine n k 0 []=true ↔ Finite (check p σ e) radius k n := by
  rw [Tree.Model.root]
  change (∃s : List Nat,s.length≤k ∧ test p σ e s n=true) ↔ _
  simp only [correct]
  constructor
  · rintro ⟨s,l,h⟩
    refine ⟨_,Nat.le_trans (List.length_filter_le _ _) l,?_,(localTest p σ e).trim _ n h⟩
    intro i u
    exact of_decide_eq_true (List.mem_filter.mp u).2
  rintro ⟨s,l,_,h⟩
  exact ⟨s,l,h⟩

end Held
end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
