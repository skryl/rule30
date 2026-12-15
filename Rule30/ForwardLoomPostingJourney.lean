import Rule30.ForwardLoomPostingCarry

/-! From the posting launch through its future head launch,
one and the same edited ordinary orbit loses the selected bit
from all complete parse candidates at all those physical times. -/
namespace Rule30.SparseTag.Posting
open Offset (raw central chosen center)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue renaming limit → endIndex
open Focus.Path (state elapsed)

variable (d m n : Nat)

theorem retained (h : chosen m n) {i : Nat}
    (a : ready d (Offset.fields m n)≤i) (l : i≤Select.index (d+1) (Offset.fields m n)) :
    let c := clock d m n true
    let w := raw (d+1) m n true
    let z := elapsed program w i
    let j := Select.index (d+1) (Offset.fields m n)
    age d (central (m+n))≤z ∧
    ∃ x y,i+x.length=j ∧ (state program w i).tape=x++true::y ∧
      c.parse (c.row z) (3*i) (x++true::y)=true ∧
      ∀ k u v,u.length=j-i → c.parse (altered d m n true z) k (u++true::v)=false := by
  dsimp only
  let xs := Offset.fields m n
  let w := raw (d+1) m n true
  let j := Select.index (d+1) xs
  let c := clock d m n true
  have g := moving d m n true i
    (fun u e => (Select.before (d+1) xs true).live u (by unfold xs;omega))
  dsimp only at g
  have e : age d (central (m+n))≤elapsed program w i := by
    rw [center m n h,ageEq]
    rcases Nat.lt_or_eq_of_le a with y|rfl
    · exact Nat.le_of_lt (Focus.Path.earlier (loaded d m n true) rfl
        (fun u q => (Select.before (d+1) xs true).live u (by unfold xs;omega)) y)
    exact Nat.le_refl _
  have f : (state program w (ready d xs)).tape=pending xs++true::List.replicate 6 false := by
    unfold w raw
    rw [posted];rfl
  have t : j=ready d xs+(pending xs).length := (times d xs).2.2.1
  change ready d xs≤i at a
  change i≤j at l
  obtain ⟨x,y,z,r⟩ := Focus.Path.carried f (i-ready d xs) (by omega)
  rw [Nat.add_sub_of_le a] at z
  have eq : i+x.length=j := by omega
  refine ⟨e,x,y,eq,z,?_,?_⟩
  · rw [←z]
    exact g.2.1
  intro k u v ul
  have atHead : c.E+elapsed program w i=launch (3*i) (x++true::y) := by
    rw [←z]
    exact (Focus.Path.reaches (p:=program) (w:=w) (k:=i)
      (fun u q => (Select.before (d+1) xs true).live u (by change i≤Select.index _ xs at l;omega))).2
  have q := persists d m n true _ e
  dsimp only at q
  have a' : Select.address (d+1) (central (m+n))=endIndex (3*i) x := by
    rw [center m n h,Select.address,endIndex]
    change 3*j=_
    omega
  rw [a'] at q
  change u.length=j-i at ul
  exact Clock.tailErased atHead q k u (by omega)

end Rule30.SparseTag.Posting
