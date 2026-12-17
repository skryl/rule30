import Rule30.BobbinOrbitLimit

/-!
A static triangular code on a blank-ended row. Recovering the bit
at j after delay d requires only sites j+d and farther east. Each
stored position j+d has an independent effect on that coordinate.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open Quad.Command.BobbinStation
open Quad.Command.BobbinStation.Flight (Blank launch arrival)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 370000

def Last (x : Row) (b : Int) := x b=true ∧ Blank x b

variable {x y : Row} {b j : Int} {d : Nat}

theorem Last.unique {c : Int} (g : Last x b) (h : Last x c) : b=c := by
  by_cases u : b<c
  · exact False.elim (by have a := g.2 _ u;rw [h.1] at a;contradiction)
  by_cases w : c<b
  · exact False.elim (by have a := h.2 _ w;rw [g.1] at a;contradiction)
  omega

theorem Last.after (g : Last x b) (t : Nat) : Last (run x t) (b+↑t) := by
  induction t with
  | zero => simpa [run] using g
  | succ t ih =>
    refine ⟨?_,g.2.later _⟩
    rw [run,step,show b+↑(t+1:Nat)-1=b+↑t by omega,ih.1,
      ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem inverse (g : Blank x b) (d : Nat) :
    launch (run x d) (b+↑d) d=x := by
  apply Classical.byContradiction
  intro h
  have e : ∀ i>b, launch (run x d) (b+↑d) d i=x i := by
    intro i l
    rw [Flight.clear _ _ _ _ (by omega),g i l]
  exact run_ne_of_bounded h e d (arrival (g.later d) d)

theorem localCode (g : Blank x b) (h : Blank y b)
    (e : ∀ i : Int, j+↑d≤i → x i=y i) :
    ∀ i : Int, j≤i → launch x b d i=launch y b d i := by
  intro i l
  by_cases c : launch x b d=launch y b d
  · rw [c]
  obtain ⟨u,v⟩ := exists_rightmost (r:=b-↑d) c (by
    intro z gt
    rw [Flight.clear _ _ _ z gt,Flight.clear _ _ _ z gt])
  have a := (v.after d).1
  rw [arrival g,arrival h] at a
  by_cases w : j≤u
  · exact False.elim (a (e _ (by omega)))
  exact v.2 i (by omega)

theorem toggles (g : Blank x b) (h : Blank y b)
    (e : Rightmost x y (j+↑d)) :
    Rightmost (launch x b d) (launch y b d) j := by
  have c : launch x b d≠launch y b d := by
    intro z
    have w := congrArg (fun u => run u d (j+↑d)) z
    dsimp only at w
    rw [arrival g,arrival h] at w
    exact e.1 w
  obtain ⟨u,v⟩ := exists_rightmost (r:=b-↑d) c (by
    intro z gt
    rw [Flight.clear _ _ _ z gt,Flight.clear _ _ _ z gt])
  have a := v.after d
  rw [arrival g,arrival h] at a
  have z := a.unique e
  rwa [←show u=j by omega]

theorem edge : Last (row false) 64021 := by
  have g : Last HiddenTile.Holly.Home.Four.Station.Tag.base 9 := by
    refine ⟨by rfl,?_⟩
    intro i l
    rw [HiddenTile.Holly.Home.Four.Station.Tag.base,HiddenTile.Holly.pack,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by decide : HiddenTile.Holly.data (HiddenTile.Holly.entry 0)<2^10)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact g.after 64012

end Rule30.ForwardLoom.Bobbin.Orbit
