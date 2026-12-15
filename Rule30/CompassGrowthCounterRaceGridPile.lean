import Rule30.CompassGrowthCounterRaceGridAdvance

/-!
For a carrier 3^c and two lower places, a common low zero
digit removes one power of three from all three terms.
A tie creates a carry that yields one on the next pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (digit)

def pile (c i j : Nat) := 3^c + 2*3^i + 3^j
def count (i j : Nat) := min i j + if i=j then 1 else 0

variable {b : Board} {m c i j : Nat}

theorem active (c i j : Nat) : 0<pile c i j := by
  have : 0<3^c := Nat.pow_pos (by decide)
  have u : 0<3^j := Nat.pow_pos (by decide)
  unfold pile
  omega

private theorem low (i : Nat) : 3^(i+1)=3^i*3 := Nat.pow_succ _ _

theorem depth (i j : Nat) : count (i+1) (j+1)=count i j+1 := by
  unfold count
  split <;> split <;> omega

theorem reduce (c i j : Nat) : pile (c+1) (i+1) (j+1)=3*pile c i j := by
  unfold pile
  rw [low c,low i,low j];omega

private theorem available (sz : pile c i j≤b.u) (ok : b.u≤b.h ↔ j≤i)
    (guard : i<j → b.u≤b.h+3^(c-i)) : Room b 0 (pile c i j) := by
  have v : 0<3^c := Nat.pow_pos (by decide)
  have p : 3^(c-i)≤3^c := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨active ..,by omega,?_⟩
  have u : 0<3^j := Nat.pow_pos (by decide)
  unfold pile
  omega

private theorem one (e : m%3=1) : digit m=1 := Fin.ext e
private theorem two (e : m%3=2) : digit m=2 := Fin.ext e
private theorem nil (e : m%3=0) : digit m=0 := Fin.ext e

theorem descend (ci : i+2≤c) (cj : j+2≤c) (sz : pile c i j≤b.u)
    (ok : b.u≤b.h ↔ j≤i) (guard : i<j → b.u≤b.h+3^(c-i)) :
    Ready b 0 (pile c i j) (count i j) := by
  induction i generalizing c j with
  | zero =>
    have a := available sz ok guard
    obtain ⟨d,rfl⟩ : ∃d,c=d+1+1 := ⟨c-2,by omega⟩
    cases j with
    | zero =>
      have w := ok.mpr (Nat.le_refl _)
      have g : pile (d+1+1) 0 0=3*(3^(d+1)+1) := by
        unfold pile;rw [low (d+1),Nat.pow_zero];omega
      refine .pass a (nil (by rw [g];omega)) ?_
      rw [show quote 0 (pile (d+1+1) 0 0)=3^(d+1)+1 by unfold quote;rw [g];omega]
      rw [g] at sz
      exact .hot ⟨by omega,by omega,by omega⟩ (one (by rw [low];omega)) w
    | succ j =>
      have g : pile (d+1+1) 0 (j+1)%3=2 := by
        unfold pile;rw [low (d+1),low j,Nat.pow_zero];omega
      exact .cold a (two g) (by omega)
  | succ i ih =>
    have a := available sz ok guard
    obtain ⟨d,rfl⟩ : ∃d,c=d+1 := ⟨c-1,by omega⟩
    cases j with
    | zero =>
      have g : pile (d+1) (i+1) 0%3=1 := by
        unfold pile;rw [low d,low i,Nat.pow_zero];omega
      exact .hot a (one g) (by omega)
    | succ j =>
      have g := reduce d i j
      rw [depth]
      refine .pass a (nil (by rw [g];omega)) ?_
      rw [show quote 0 (pile (d+1) (i+1) (j+1))=pile d i j by unfold quote;rw [g];omega]
      rw [g] at sz
      apply ih (by omega) (by omega) (by omega) (by omega)
      intro l
      have r := guard (by omega)
      rwa [show d+1-(i+1)=d-i by omega] at r

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
