import Rule30.HiddenTileIvyRimClock

/-! A single neighbor flip in an ordinary slot-3 turn.
The clock keeps the entire beat while the register takes
exactly the slot-2 transition for that instruction. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Twig (Feed state)
open Fir (view)

variable {x : Row} {f : Feed} {i : Slot} {k p t : Nat}

theorem drop.local (x : Row) (k t : Nat) :
    block (drop x k (period*k+t))=swing (orbit (block x) k) t := by
  rw [drop,block,tap,Alder.resume,Willow.view_change,orbit,block,Fir.view_run]
  rfl

theorem drop.edit (x : Row) (k : Nat) :
    drop x k (tap k) 1=(!run x (tap k) 1) := by
  rw [drop,Alder.change,if_neg (by omega),Nat.sub_self,run,Mast.flip,if_pos rfl]

theorem Ready.covered (g : Ready x f i) (a : state f 0 i k=3) (l : t<period*(k+1)) :
    drop x k t 0=run x t 0 := by
  by_cases v : t<period*k
  · rw [drop,Alder.change,if_pos (by unfold tap;omega)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show period*k≤t by omega)
  have j := g.stage k
  rw [a] at j
  have q := masked j (t:=u) (by unfold period at *;omega)
  rw [←drop.local,block,view,show (16846:Int)+sensor=0 by decide] at q
  rw [q,snapshot,Int.add_zero]

theorem Ready.swung (g : Ready x f i) (a : state f 0 i k=3) :
    Aligned (block (drop x k (period*(k+1)))) f (k+1) (f k 2) := by
  rw [Nat.mul_succ,drop.local]
  have j := g.stage k
  rw [a] at j
  exact returned j

theorem drop.after (x : Row) (k u : Nat) :
    block (drop x k (period*(k+1+u)))=orbit (block (drop x k (period*(k+1)))) u := by
  rw [Nat.mul_add,drop,Pine.afterEdit _ _ _ (by unfold tap period;omega),orbit,
    block,block,Fir.view_run]

theorem Ready.replay (g : Ready x f i) (a : state f 0 i k=3) (u : Nat) :
    Aligned (block (drop x k (period*(k+1+u)))) f (k+1+u)
      (state f (k+1) (f k 2) u) := by
  rw [drop.after]
  exact (g.swung a).after u

theorem Ready.cellsAfter (g : Ready x f i) (a : state f 0 i k=3) (u : Nat) :
    cells (drop x k) (k+1+u)=state f (k+1) (f k 2) u := by
  have h := Willow.cells (g.replay a u)
  rw [block,view,view] at h
  rw [cells,if_neg (by omega),show drop x k (period*(k+1+u)) 16850=_ from h.1,
    show drop x k (period*(k+1+u)) 16853=_ from h.2,Twig.pair.restore]

theorem Ready.stop (g : Ready x f i)
    (a : ∀u,u≤k → older (state f 0 i u)=true)
    (b : state f 0 i k=3) (e : older (f k 2)=false) : Break (drop x k) f (k+1) := by
  have z (t : Nat) :
      drop x k (period*(k+1)+t) 0=run (block (drop x k (period*(k+1)))) t sensor := by
    rw [drop,Pine.afterEdit _ _ _ (by unfold tap period;omega),block,Fir.view_run,view]
    rfl
  have v := aligned (g.swung b)
  constructor
  · intro t l
    by_cases h : t<period*(k+1)
    · rw [g.covered b h]
      exact before (fun u q => g.beat (a u (by omega : u≤k))) h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show period*(k+1)≤t by omega)
    have w : u<24460 := by unfold mark at l;omega
    rw [z,clock.atTurn _ _ (by unfold period;omega)]
    exact quiet v (ideal _ _) w
  rw [clock.low,mark,z,Rim.branch v,e]
  decide

end Rule30.HiddenTile.Ivy.Rim
