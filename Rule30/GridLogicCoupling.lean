import Rule30.GridLogicRaw

/-!
Separate causal use of one physical cell from a dependence on
the original input variables. The second clock is fixed, with
a two-tick masked product after the new operand arrives.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (lag)
open DelayWord (replace)
open Product (Mask applyGate)

theorem immediate (y : Row) :
    step (replace y 1 (!y 1)) 1=
      (step y 1 ^^ !y 2) := by
  let v := replace y 1 (!y 1)
  change (v 0 ^^ (v 1 || v 2))=(y 0 ^^ (y 1 || y 2) ^^ !y 2)
  simp only [v,replace,if_neg (show (0:Int)≠1 by decide),if_pos rfl,
    if_neg (show (2:Int)≠1 by decide)]
  exact (show ∀ a b c : Bool,(a ^^ (!b || c))=(a ^^ (b || c) ^^ !c)
    by decide) _ _ _

theorem second_tick {y : Row} (h : y 2=true) :
    run (replace y 1 (!y 1)) 2 1= !run y 2 1 := by
  have u := (Wire.Head.used y 1 0).1
  have g : lag y 1=2 := if_pos h
  simp only [g,run] at u
  exact u

theorem before (p : Library) (k : Key) (s : Input) (w v : Digits) :
    ∀ j,j+1<2*20 → tape p 38 k s v j=tape p 38 k s w j := by
  intro j l
  simp only [tape,if_pos (show j≤38 by omega)]

theorem after_product (p : Library) (k : Key) (s : Input) :
    ∃ a : Mask, ∀ w : Digits,
      let x := board p 38 k s w
      run x 51 1=applyGate a (run x 49 1) (w 1) (w 2) := by
  let z : Digits := fun _ => false
  obtain ⟨a,g⟩ := Product.overlap 0 (packet s) (tape p 38 k s z) 20
  refine ⟨a,fun w => ?_⟩
  have e := g (tape p 38 k s w) (before p k s z w)
  rw [show tape p 38 k s w (2*20)=w 1 by simp [tape],
    show tape p 38 k s w (2*20+1)=w 2 by simp [tape]] at e
  exact e

/-- Two fixed later instructions after the four-input result.
The extra XOR input and both product operands are literal bits. -/
theorem two_gates {p : Library} (last : p 38=0) (verified : ∀ s,PairCheck p s)
    (k : Key) (s : Input) :
    ∃ a : Mask,∀ w : Digits,
      let x := board p 38 k s w
      run x 48 1=value k s ∧
      run x 49 1=(value k s ^^ w 0) ∧
      run x 51 1=applyGate a (value k s ^^ w 0) (w 1) (w 2) := by
  obtain ⟨a,g⟩ := after_product p k s
  refine ⟨a,fun w => ?_⟩
  have q := raw_pair last verified k s w
  refine ⟨q.1,q.2,?_⟩
  exact (g w).trans (congrArg (fun u => applyGate a u (w 1) (w 2)) q.2)

end Rule30.Grid.Logic
