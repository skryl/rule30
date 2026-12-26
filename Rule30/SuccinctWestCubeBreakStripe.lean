import Rule30.HiddenTileRestartGrowth
import Rule30.Front

/-! A stationary witness for a rightmost error in a finite alternating
strip. There is no assumption on either continuation. -/
namespace Rule30.Succinct.West.Wave.Cube.Stripe
open HiddenTile.Restart
set_option Elab.async false
set_option maxHeartbeats 3800000
attribute [local irreducible] Rule30.run

def mark (x : Row) := x 0=false ∧ ∀i : Int,1≤i → i≤10 → x i=decide (i%2=0)

theorem arrive {x : Row} {d : Nat} (l : 45≤d)
    (a : ∀i : Int,-↑d<i → i≤0 → x i=decide (i%2=0))
    (b : x (-↑d)≠decide ((-↑d:Int)%2=0)) :
    mark (run x d) ∧ ∀t,t<d → ¬mark (run x t) := by
  let y : Row := fun i => if i= -↑d then decide (i%2=0) else x i
  have e : Rightmost x y (-↑d) := by
    refine ⟨?_,fun i g => ?_⟩
    · simpa [y] using b
    simp [y,show i ≠ -↑d by omega]
  have g : Bar y 0 (-↑d) 0 := by
    intro i u v
    rw [Rule30.run]
    unfold y
    split
    · rfl
    exact a i (by omega) v
  have z := g.grow (by decide) (by omega)
  have z := z.grow (by decide) (by omega)
  have z := z.grow (by decide) (by omega)
  have z := z.grow (by decide) (by omega)
  have z := z.grow (by decide) (by omega)
  have w : Bar y d 0 10 := by
    have k := z.move (by decide) (d-45)
    rw [show 0+9+9+9+9+9+(d-45)=d by omega,
      show -↑d+9+9+9+9+9+↑(d-45:Nat)=(0:Int) by omega] at k
    exact k
  have p := e.after d
  rw [show (-↑d:Int)+↑d=0 by omega] at p
  constructor
  · constructor
    · have u : run y d 0=true := w 0 (by decide) (by decide)
      have v := p.1
      rw [u] at v
      exact Bool.eq_false_iff.mpr v
    intro i u v
    exact (p.2 i (by omega)).trans (w i (by omega) v)
  intro t h
  rintro ⟨v,_⟩
  have f : run y t 0=true := by
    simpa only [Nat.zero_add] using g.move (by decide) t 0 (by omega) (by decide)
  rw [(e.after t).2 0 (by omega),f] at v
  contradiction

end Rule30.Succinct.West.Wave.Cube.Stripe
