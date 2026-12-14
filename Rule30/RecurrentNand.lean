import Rule30.RecurrentReset
import Rule30.Ruler

/-!
A two-input NAND feeds an unbounded line of physical NOT gates.
The two input sites are 21 and 32. At tick 419 the three neighboring
sites at −121, −120 and −119 read one, zero and the AND of the inputs.
Rule 30 itself computes NAND at site −120 on tick 420.
-/
namespace Rule30.Recurrent.Line
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def initial (a b : Bool) : Nat :=
  0xaeab9338e3a667b9c9fa0190dda37d429e943e99e304b330e43a6004de1d7eea |||
  (if a then 1 <<< 21 else 0) ||| (if b then 1 <<< 32 else 0)

def source (a b : Bool) := seed 256 (initial a b)

theorem sites (a b : Bool) : source a b 21 = a ∧ source a b 32 = b := by
  decide +revert +kernel

theorem other (a b : Bool) (i : Int) (u : i ≠ 21) (v : i ≠ 32) :
    source a b i = source false false i := by
  unfold source seed
  split
  · rfl
  · split
    · have off (j : Nat) (ne : i ≠ j) (w : Bool) :
          Nat.testBit (if w then 1 <<< j else 0) i.toNat = false := by
        cases w <;> simp [Nat.one_shiftLeft,Nat.testBit_two_pow,show j ≠ i.toNat by omega,
          show i.toNat ≠ j by omega]
      simp only [initial,Nat.testBit_or,off 21 u,off 32 v]
    · rfl

private def route (a b : Bool) := parse (if a then
  if b then "33333133333333333333333333333333333333333313313333333313333333333333333333333333333333333333333333333333113333333133333333333133333131333331333333" else "33333133333333333333333333333333333333333313313333333333333133333333331333311333313333333333333333333333131333333333333333333333333333333333333313"
  else if b then "33333133333333333333333333333333333333333313313333333333333333333333333331333333333333133333333331333331333333333333313333333333333333331333331331" else "3333313333333333333333333333333333333333331331333333333333331331333333333133133333333333333313333333331133333333331313333311333333333333333333333333")

set_option maxRecDepth 4000 in
theorem nand_ok (a b : Bool) :
    prepared 32 256 (initial a b) (phaseBit (a && b)) (route a b) = true := by
  decide +revert +kernel

theorem launch (a b : Bool) : Ready (frame (source a b) 32) (phaseBit (a && b)) :=
  pass (seed_left _ _) (seed_word _ _) (by decide) (nand_ok a b)

theorem nand (a b : Bool) :
    read (run (source a b) 419) (-121) = (true,false,a && b) ∧
    run (source a b) 420 (-120) = !(a && b) := by
  have u := (launch a b).read
  rw [phaseBit_values] at u
  have r : read (run (source a b) 419) (-121) = (true,false,a && b) := by
    simp only [read] at *
    unfold frame at u
    simp only [translate,← run_add] at u
    exact u
  refine ⟨r,?_⟩
  have q := local_gate (source a b) 32
  change run (source a b) 420 (-120) =
    localRule (read (run (source a b) 419) (-121)).1 (read (run (source a b) 419) (-121)).2.1
      (read (run (source a b) 419) (-121)).2.2 at q
  rw [r] at q
  rw [q]
  cases a <;> cases b <;> rfl

end Rule30.Recurrent.Line
