import Rule30.HiddenTileBufferInput

/-! Through tick 781, all four combinations of the two input
bits present exactly the same pair to the next region. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece

variable {x : Row} {j : Int} {e b : Bool} {t p : Nat} {bs : List Piece}

theorem farPair (c : Cold x j p bs) (q : Strip x j 2 (idlePair p)) :
    Strip x (j-↑(width bs)) 2 (idlePair (p+offset bs)) := by
  induction bs generalizing j p with
  | nil => simpa [width,offset] using q
  | cons b bs ih =>
    rw [Cold] at c
    rw [width,offset,←Nat.add_assoc,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    exact ih c.2 (piecePair c.1)

theorem warmPair (c : Hot x j bs) (l : t<ticks bs) :
    Strip (frame x t) (j-↑(width bs)) 2 (idlePair (t+offset bs)) := by
  induction bs generalizing x j t with
  | nil => simp [ticks] at l
  | cons b bs ih =>
    rw [ticks] at l
    rw [width,offset,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    by_cases h : t<cost b
    · obtain ⟨u,i,hi,v⟩ := c.strip t (by omega)
      have g := List.all_eq_true.mp (Pace.checked b t h) i (List.mem_range.mpr hi)
      rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at g
      rw [show t+(phase b+offset bs)=phase b+t+offset bs by omega]
      exact farPair u (v.trim g.1.1 g.1.2)
    have z := ih c.next (t:=t-cost b) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega : cost b≤t)] at z
    have u := reset b
    unfold idlePair clock at *
    rwa [show (t+(phase b+offset bs))%17=(t-cost b+offset bs)%17 by omega]

theorem Carry.clock (p : Carry x j e b) (l : t<782) :
    Strip (frame x t) (j-906) 2 (idlePair t) := by
  have u : width (line b)=906 ∧ ticks (line b)=782+17*b.toNat ∧ offset (line b)%17=0 :=
    by cases b <;> decide
  rw [show j-906=j-↑(width (line b)) by omega]
  by_cases h : t<wait e
  · have z := farPair (p.1.hold p.2 (by omega : t≤wait e)) (p.1.1 _ h)
    unfold idlePair HiddenTile.clock at *
    rwa [show (t+offset (line b))%17=t%17 by omega] at z
  have z := warmPair (p.1.hot p.2) (t:=t-wait e) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega : wait e≤t)] at z
  unfold idlePair HiddenTile.clock at *
  rwa [show (t-wait e+offset (line b))%17=t%17 by unfold wait at *;omega] at z

end Rule30.HiddenTile.Buffer
