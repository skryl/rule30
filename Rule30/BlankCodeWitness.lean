import Rule30.BlankCode

/-!
The wrong word can always be found by testing just the eight
three-tile inputs with blank tails, reading the central block.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

def three (a c e : Bool) : Row := fun j =>
  if j= -1 then a else if j=0 then c else if j=1 then e else false

def Legal (m : Nat) (w x : Row) :=
  ∃ v : Bool, ∀ i : Int, 0≤i → i<↑m → run (code m w x) m i = (v && w i)

theorem localize (hm : 0<m) (x : Row) (lo : 0≤b) (hi : b<↑m) :
    run (code m w x) m b =
      run (code m w (three (x (-1)) (x 0) (x 1))) m b := by
  apply light_cone
  intro j l r
  have a : -1 ≤ j/↑m := (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  have e : j/↑m < 2 := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [code,code]
  rcases show j/↑m= -1 ∨ j/↑m=0 ∨ j/↑m=1 by omega with u|u|u <;> rw [u] <;> rfl

theorem sufficient (hm : 0<m) (tests : ∀a c e, Legal m w (three a c e)) : Closed m w := by
  intro x
  have words (j : Int) : ∃ v : Bool, ∀ i : Int, 0≤i → i<↑m →
      run (code m w x) m (i+j*↑m) = (v && w i) := by
    let y : Row := fun i => x (i+j)
    obtain ⟨v,h⟩ := tests (y (-1)) (y 0) (y 1)
    refine ⟨v,fun i l r => ?_⟩
    rw [shift_run w x hm,localize hm y l r]
    exact h i l r
  obtain ⟨y,e⟩ := Classical.axiomOfChoice words
  refine ⟨y,?_⟩
  funext j
  have l := Int.emod_nonneg j (show (m:Int)≠0 by omega)
  have r := Int.emod_lt_of_pos j (show 0<(m:Int) by omega)
  have z := e (j/↑m) (j%↑m) l r
  rw [Int.add_comm,Int.mul_comm,Int.ediv_add_emod] at z
  exact z

theorem witness (wide : 2≤m) (used : Used m w) :
    ∃ a c e : Bool, ¬ Legal m w (three a c e) := by
  apply Classical.byContradiction
  exact fun no => impossible wide used (sufficient (by omega) fun a c e =>
    Classical.byContradiction fun h => no ⟨a,c,e,h⟩)

end Rule30.BlankCode
