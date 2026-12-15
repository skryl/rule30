import Rule30.HiddenTileIvyRimStage

/-! Live control immediately beside a protected clock. The first
changed neighbor participates in the next rule evaluation. The
clock survives a neighboring flip but the returned packet changes. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older)
open Twig (Map)

variable {x y z : Row} {m : Map} {i j : Slot} {b c : Bool} {t k : Nat}

theorem quiet (g : Literal.Stage x i m z) (h : Literal.Stage y j m z) (a : t<24460) :
    run x t sensor=run y t sensor := by
  by_cases u : t<gate
  · exact initial g h u (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show gate≤t by omega)
  rw [exit,exit]
  exact openSame (launch g).free (launch h).free (by unfold gate at a;omega)

theorem branch (g : Literal.Stage x i m z) : run x 24460 sensor=(!older i) := by
  rw [show 24460=gate+8 by decide,exit]
  exact sense (launch g).free

theorem equal (g : Literal.Stage x (on b) m z) (h : Literal.Stage y (on c) m z)
    (a : t<period) : run x t sensor=run y t sensor := by
  by_cases u : t<gate
  · exact initial g h u (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show gate≤t by omega)
  rw [exit,exit]
  exact high (launch g) (launch h) (by unfold period gate at a;omega)

theorem neighborhood (g : Literal.Stage x (on b) m z) (h : Literal.Stage y (on c) m z)
    (a : t<24520) : run x t (sensor+1)=run y t (sensor+1) := by
  by_cases u : t<gate
  · exact initial g h u (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show gate≤t by omega)
  rw [exit,exit]
  exact near (launch g).free (launch h).free (by unfold gate at a;omega)

theorem active (g : Literal.Stage x (on b) m z) (a : k<3) :
    run x (24520+2*k) sensor=true ∧ run x (24520+2*k) (sensor+1)=b := by
  rw [show 24520+2*k=gate+(68+2*k) by unfold gate;omega,exit,exit]
  exact touch (launch g).free a

theorem masked (g : Literal.Stage x 3 m z) (a : t<period) :
    swing x t sensor=run x t sensor := by
  by_cases d : t<gate
  · rw [swing,Alder.change,if_pos (by unfold gate at d;omega)]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show gate≤t by omega)
  have e := shadow (t:=r) (launch g).free (by unfold gate period at a;omega)
  rw [←swingAt,Fir.view] at e
  rw [exit]
  exact e

end Rule30.HiddenTile.Ivy.Rim
