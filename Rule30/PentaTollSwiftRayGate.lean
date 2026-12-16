import Rule30.PentaTollEyeCausal

/-! At the eastern edge of an ordinary Eye pickup the two outermost
right ancestors drop out. In one phase the remaining input is a
single inverted bit. In the other it is an eight-bit truth table. -/
namespace Rule30.Penta.Toll.Swift.Ray
open Rule30.Packet (Has evolve)
open Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

def mask := 0x150015d015000c44150015d015000c44150015d015000c44150015d015000544
def block (x : Row) (j : Int) (n : Nat) := pack (fun i => x (j+i)) n

theorem read (x : Row) (j : Int) (n : Nat) : Has x j n (block x j n) := by
  intro i l
  simp [block,pack_bit,l]

private theorem first : ∀a : Fin 256,∀b : Fin 4,
    (evolve (join 1 21 (join 1 13 0xa82 a.val) b.val) 11).testBit 0=mask.testBit a.val := by
  decide +kernel

private theorem second : ∀a : Fin 2,∀b : Fin 4,
    (evolve (join 1 23 (join 1 22 0x1a487d a.val) b.val) 12).testBit 0=(!a.val.testBit 0) := by
  decide +kernel

theorem low {x : Row} (h : Has x 209 13 0xa82) :
    run x 11 220=mask.testBit (block x 222 8) := by
  have a := h.append (read x 222 8)
  have b := a.append (read x 230 2)
  have c := b.after (m:=1) 11 (by decide) 0 (by decide)
  exact c.symm.trans (first ⟨block x 222 8,pack_lt _ _⟩ ⟨block x 230 2,pack_lt _ _⟩)

theorem high {x : Row} (h : Has x 208 22 0x1a487d) :
    run x 12 220=(!x 230) := by
  have a := h.append (read x 230 1)
  have b := a.append (read x 231 2)
  have c := b.after (m:=1) 12 (by decide) 0 (by decide)
  have r := c.symm.trans (second ⟨block x 230 1,pack_lt _ _⟩ ⟨block x 231 2,pack_lt _ _⟩)
  rw [show (block x 230 1).testBit 0=x 230 from read x 230 1 0 (by decide)] at r
  exact r

theorem outer (u : Fin 128) :
    mask.testBit u.val≠mask.testBit (u.val+128) ↔ u.val=8 ∨ u.val=11 := by
  decide +revert +kernel

def Same (x y : Row) (i : Int) := ∀j : Int,j<i → x j=y j

theorem Same.after {x y : Row} {i : Int} (h : Same x y i) (n : Nat) :
    Same (run x n) (run y n) (i-n) := by
  induction n with
  | zero => intro j l;exact h j (by omega)
  | succ n ih =>
    intro j l
    rw [run,run,step,step,ih _ (by omega),ih j (by omega),ih _ (by omega)]

theorem unchanged {x y : Row} (e : Same x y 231)
    (h : Has (step x) 209 13 0xa82 ∨ Has x 208 22 0x1a487d) :
    run x 12 220=run y 12 220 := by
  rcases h with a|a
  · have d : Same (step x) (step y) 230 := e.after 1
    have b : Has (step y) 209 13 0xa82 := fun i l => (a i l).trans (d _ (by omega))
    have g : block (step x) 222 8=block (step y) 222 8 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases l : i<8
      · simp [block,pack_bit,l,d _ (show 222+(i:Int)<230 by omega)]
      simp [block,pack_bit,l]
    rw [show 12=1+11 by decide,run_add,run_add]
    exact (low a).trans ((congrArg (Nat.testBit mask) g).trans (low b).symm)
  have b : Has y 208 22 0x1a487d := fun i l => (a i l).trans (e _ (by omega))
  rw [high a,high b,e _ (by decide)]

end Rule30.Penta.Toll.Swift.Ray
