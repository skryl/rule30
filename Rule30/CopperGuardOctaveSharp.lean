import Rule30.CopperGuardOctaveLimit

/-! Sharpness at phase four. Both literal operands influence
the second sample. All farther eastern cells remain arbitrary. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false


def inputs (a b : Bool) := 19+32*a.toNat+128*b.toNat

private theorem trial : ∀a b : Bool,
    let y := run (Quick.state 4 (inputs a b)) 3
    y 1=false ∧ delay y=Quick.nand a b := by decide +kernel

variable {x : Row} {a b : Bool}

theorem probe (h : Cap x 4) (e : word x 1 10=inputs a b) :
    run x 3 1=false ∧ delay (run x 3)=Quick.nand a b := by
  have v (j : Int) (l : j≤7) :
      run x 3 j=run (Quick.state 4 (inputs a b)) 3 j := by
    apply light_cone
    intro i _ u
    by_cases r : i≤0
    · rw [h i r,Quick.left _ _ r]
    rw [show i=1+↑(i-1).toNat by omega,Quick.right,←e,
      word_bit _ _ (show (i-1).toNat<10 by omega)]
  have s : delay (run x 3)=delay (run (Quick.state 4 (inputs a b)) 3) := by
    unfold delay plate late
    repeat' rw [word_bit _ _ (by decide)]
    repeat' rw [v _ (by decide)]
  rw [v _ (by decide),s]
  exact trial a b

theorem choice (h : Cap x 4) (e : word x 1 10=inputs a b) :
    run x 11 1=Quick.nand a b ∧
    (FirstPair x 0 12 ↔ Quick.nand a b=true) ∧
    (Quiet x ↔ Quick.nand a b=false) := by
  obtain ⟨r,z⟩ := probe h e
  have p : Cap (run x 3) 7 := h.opening.2
  have d := (p.returning r).2.trans z
  refine ⟨?_,?_⟩
  · exact (show run x 11=run (run x 3) 8 from run_add x 3 8) ▸ d
  rw [exactTime h,silent h,verdict,show wait 4=3 by decide]
  cases y : Quick.nand a b <;> simp [r,z,y]

theorem sharp : FirstPair (Quick.state 4 19) 0 12 := by
  apply (exactTime (p:=4) (fun _ l => Quick.left _ _ l)).mpr
  decide +kernel

end Rule30.Copper.GuardOctave
