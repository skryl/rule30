import Rule30.HiddenTileIvyRimQueue

/-! The clock can survive further live writes after the changed
input. Its first failure is on the first subsequent low packet. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Twig (Feed state)
open Fir (view)

variable {x : Row} {f : Feed} {i : Slot} {k d : Nat}

theorem drop.snapshot (x : Row) (k u t : Nat) (j : Int) :
    drop x k (period*(k+1+u)+t) j=
    run (block (drop x k (period*(k+1+u)))) t (sensor+j) := by
  rw [drop,Pine.afterEdit _ _ _ (by unfold tap period;omega),block,Fir.view_run,view,sensor]
  congr 1;omega

theorem Ready.later (g : Ready x f i)
    (a : ∀u,u≤k → older (state f 0 i u)=true)
    (b : state f 0 i k=3)
    (e : ∀u,u<d → older (state f (k+1) (f k 2) u)=true)
    (h : older (state f (k+1) (f k 2) d)=false) :
    Break (drop x k) f (k+1+d) := by
  have q (v : Nat) (l : v<k+1+d) : Beat (drop x k) f v := by
    intro t w
    by_cases p : v≤k
    · rw [g.covered b (by unfold period at *;omega)]
      exact g.beat (a v p) _ w
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤v by omega)
    have j := aligned (g.replay b u)
    have r := e u (by omega)
    have c : state f (k+1) (f k 2) u=on (newer (state f (k+1) (f k 2) u)) := by
      rw [on,←r,Twig.pair.restore]
    rw [c] at j
    rw [drop.snapshot,Int.add_zero]
    exact equal j (ideal _ _) w
  have v := aligned (g.replay b d)
  constructor
  · intro t l
    by_cases p : t<period*(k+1+d)
    · exact before q p
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show period*(k+1+d)≤t by omega)
    have w : u<24460 := by unfold mark at l;omega
    rw [drop.snapshot,Int.add_zero,clock.atTurn _ _ (by unfold period;omega)]
    exact quiet v (ideal _ _) w
  rw [clock.low,mark,drop.snapshot,Int.add_zero,Rim.branch v,h]
  decide

end Rule30.HiddenTile.Ivy.Rim
