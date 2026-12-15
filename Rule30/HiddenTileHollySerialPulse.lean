import Rule30.HiddenTileHollySerialCone

/-! Two ordinary serial runs under a common control differ on
the sensor only at the missing highs, including all future ticks. -/
namespace Rule30.HiddenTile.Holly.Home.Serial
open Ivy.Fifo (Word)

variable {x y z : Row} {ms : Codebook} {i j : Value} {t : Nat}

theorem early (g : Packet x (Launch z) i) (h : Packet y (Launch z) j) (a : t<965) :
    run x t sensor=run y t sensor := by
  by_cases u : t<325
  · exact sameWest g.base h.base (by unfold sensor;omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
  rw [resume,resume y]
  exact sameWest (sent (y:=cold z) g).base (sent (y:=cold z) h).base (by unfold sensor;omega)

theorem Loaded.same (g : Loaded x ms i) (h : Loaded y ms j) (t : Nat)
    (l : ∀k,k≤ms.length → t≠mark k) : run x t sensor=run y t sensor := by
  induction ms generalizing x y i j t with
  | nil =>
    by_cases q : t<965
    · exact early (z:=low) g h q
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 965≤t by omega)
    have a : v≠326 := by
      have e := l 0 (Nat.zero_le _)
      unfold mark at e
      omega
    rw [g.beat _ (Or.inr rfl),h.beat _ (Or.inr rfl),Home.beat,Home.beat,
      if_neg (by omega),if_neg (by omega)]
  | cons f ms ih =>
    by_cases q : t<period
    · have u := l 0 (Nat.zero_le _)
      exact Cycle.equal (f:=f) (y:=tape ms) g h (by unfold period at q;omega)
        (by unfold mark at u;omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show period≤t by omega)
    rw [run_add,run_add y]
    apply ih g.advance h.advance
    intro k z
    have a := l (k+1) (by rw [List.length_cons];omega)
    unfold mark period at *
    omega

theorem Loaded.difference (g : Loaded x ms i) (h : Loaded y ms j) (t : Nat) :
    run x t sensor≠run y t sensor ↔ ∃k,k≤ms.length ∧ t=mark k ∧
      (value ms i k=4 ↔ value ms j k≠4) := by
  constructor
  · intro v
    have u : ∃k,k≤ms.length ∧ t=mark k := by
      apply Classical.byContradiction
      intro z
      exact v (g.same h t (fun k l a => z ⟨k,l,a⟩))
    obtain ⟨k,l,rfl⟩ := u
    rw [g.pulse l,h.pulse l] at v
    refine ⟨k,l,rfl,?_⟩
    by_cases q : value ms i k=4 <;> by_cases p : value ms j k=4 <;> simp_all
  rintro ⟨k,l,rfl,u⟩
  rw [g.pulse l,h.pulse l]
  by_cases q : value ms i k=4 <;> by_cases p : value ms j k=4 <;> simp_all

end Rule30.HiddenTile.Holly.Home.Serial
