import Rule30.RecurrentDualTrace

/-!
Two further autonomous visits on the same rays. Both second writes
are complemented and then their parity appears on the low ray.
-/
namespace Rule30.Recurrent.Dual
open Rule30.Packet Plan.Packed Line

private def samples (z : Nat) := (z.testBit 903,z.testBit 907)

set_option maxRecDepth 6000 in
private theorem verify (p : Command) (g e : Bool) :
    let z := atFirst (pack p) g e
    let a := write2 p (g ^^ e)
    samples (evolve z 2) = (!a.1,!a.2) ∧
    samples (evolve z 3) = (a.1 ^^ a.2,p.2.1) := by
  obtain ⟨a,b,c⟩ := p
  dsimp only
  decide +revert +kernel

theorem Setup.further {x y : Row} {p : Command} {g : Bool}
    (r : Setup x y p g) (e : Bool) :
    let a := write2 p (g ^^ e)
    let z := seen x e
    (run z 2 51,run z 2 55) = (!a.1,!a.2) ∧
    (run z 3 52,run z 3 56) = (a.1 ^^ a.2,p.2.1) := by
  have h := window (valid p) r (correct p g e)
  have f := h.after (m:=908) 2 (by cases g <;> decide)
  have s := h.after (m:=908) 3 (by cases g <;> decide)
  have a := verify p g e
  simp only [samples,f 903 (by decide),f 907 (by decide),s 903 (by decide),s 907 (by decide)] at a
  exact a

theorem further (ps : List Command) (a b : Bool) (n i : Nat)
    {p : Command} (le : i ≤ n) (eq : ps[i]? = some p) :
    let x := panel ps a b n
    let z := front (Ruler.frame x 59) i
    front (Ruler.frame x 60) i = (!z.1,!z.2) ∧
    front (Ruler.frame x 61) i = (z.1 ^^ z.2,p.2.1) := by
  have s := ((active intervals ps a b i).setup eq).further false
  dsimp only at s ⊢
  rw [unmarked,Bool.xor_false,← run_add,← run_add,
    show (58:Nat)+2=60 by rfl,show (58:Nat)+3=61 by rfl] at s
  have t := (second_visit ps a b n i le eq).2
  rw [t]
  rw [← there _ _ _ _ _ le 60 51 (by decide),← there _ _ _ _ _ le 60 55 (by decide),
    ← there _ _ _ _ _ le 61 52 (by decide),← there _ _ _ _ _ le 61 56 (by decide)] at s
  exact s

end Rule30.Recurrent.Dual
