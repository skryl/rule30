import Rule30.MovingReelRecastAddress

/-!
Changing a single physical address in the initial patch reverses
the chosen returned bit. Every earlier contact and the current
presence indicator are unchanged. This diagnostic does not assert
that later words survive the intervention.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open Sand (Difference)
open Rotor.Front.Pair.Compass.Growth (replace)

def flip (x : Row) (i : Nat) := replace x (location i) (!(x (location i)))

theorem signal (x : Row) (i : Nat) :
    data (flip x i) i= (!(data x i)) ∧
    valid (flip x i) i=valid x i ∧
    (∀j<i,data (flip x i) j=data x j ∧ valid (flip x i) j=valid x j) ∧
    ∀j≤i,run (flip x i) (143*j) 9=run x (143*j) 9 := by
  have p : Difference (flip x i) x (location i) := by
    constructor
    · rw [flip,replace,if_pos rfl]
      cases x (location i) <;> decide
    intro j w
    rw [flip,replace,if_neg (by omega)]
  have d := p.move (143*i+132)
  rw [show location i+↑(143*i+132:Nat)=3 by unfold location;omega] at d
  unfold valid data output
  refine ⟨?_,d.2 5 (by decide),?_,?_⟩
  · exact (by decide : ∀a b : Bool,a≠b → a= (!b)) _ _ d.1
  · intro j w
    have e := (p.move (143*j+132)).2
    exact ⟨e 3 (by unfold location;omega),e 5 (by unfold location;omega)⟩
  intro j w
  exact (p.move (143*j)).2 _ (by unfold location;omega)

variable {u v : Word} {r h i : Nat} {b : Bool}

theorem access (f : Active u r h v true) (g : v[i]?=some b) :
    let z := row u r
    let k := h+1+i
    let x := flip z k
    data z k=b ∧ data x k= (!b) ∧ valid x k=true ∧ run x (143*k) 9=true ∧
      ∀j<k,data x j=data z j ∧ valid x j=valid z j := by
  have q := retained f g
  have p := signal (row u r) (h+1+i)
  dsimp only
  have m : data (row u r) (h+1+i)=b := by rw [data,output,run_add];exact q.2.2.1
  have n : valid (row u r) (h+1+i)=true := by rw [valid,output,run_add];exact q.2.1
  rw [p.1,p.2.1,p.2.2.2 _ (Nat.le_refl _),m,n]
  exact ⟨rfl,rfl,rfl,q.1,p.2.2.1⟩

end Rule30.MovingReel.Recast
