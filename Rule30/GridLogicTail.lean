import Rule30.GridLogicGuard

/-!
Every handoff after the library still takes place in the same
fixed column. A new literal digit can switch its physical operand
and its output without changing the prior results or the delay.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (time lag operand)
open DelayWord (replace)

theorem adapt (p : Library) (k : Key) (s : Input) (w : Digits) (start j : Nat)
    (g : 48≤start) :
    let x := board p 38 k s w
    let t := time x 1 start j
    let u := time x 1 start (j+1)
    let v := Wire.Head.flip w (u-49)
    let z := board p 38 k s v
    let y := run x t
    start+j≤t ∧ t<u ∧ u≤t+2 ∧
    run x u 1=(y 1 ^^ operand y 1) ∧
    run (replace y 1 (!y 1)) (lag y 1) 1= !run x u 1 ∧
    (∀ r<u,run x r 1=run z r 1) ∧
    lag (run z t) 1=lag y 1 ∧ operand y 1≠operand (run z t) 1 ∧ run x u 1≠run z u 1 := by
  let x := board p 38 k s w
  let t := time x 1 start j
  let r := lag (run x t) 1
  have l : 1≤r ∧ r≤2 := Wire.Head.bounds _ _
  have a : start+j≤t := (Wire.Head.speed _ _ _ _).1
  have b := Wire.Head.chain x 1 start j
  refine ⟨a,show t<t+r by omega,show t+r≤t+2 by omega,b.1,b.2,?_⟩
  let i := t+r-49
  have e := Wire.Stream.tail 0 (packet s) (Wire.Head.flipped (tape p 38 k s w) (38+1+i))
  rw [←fresh,show Wire.Stream.beginTime 0=9 from rfl,
    show 9+(38+1+i)=t-1+r by unfold i;omega] at e
  rw [show r=lag (run x (t-1+1)) 1 by rw [show t-1+1=t by omega]] at e
  have c := Wire.Beat.fresh (k:=t-1) e
  dsimp only at c
  rw [show t-1+1=t by omega] at c
  exact c

/-- After the low eastern guard, the next result selects the next
one- or two-tick delay. This second choice is made by the running
cells, even with an entirely blank suffix. -/
theorem repeats (k : Key) (s : Input) (w : Digits) :
    let x := guard k s w
    let y := run x 48
    let z := run x 49
    let r := lag z 1
    z 1=(value k s ^^ y 0) ∧
      run x (49+r) 1=(z 1 ^^ operand z 1) ∧
      run (replace z 1 (!z 1)) r 1= !run x (49+r) 1 ∧
      lag (step (replace y 1 (!y 1))) 1=3-r :=
  ⟨(xor_gate k s w).1,Wire.Head.execute _ _ _,(Wire.Head.used _ _ _).1,
    Wire.Head.replace_choice _ _⟩

end Rule30.Grid.Logic
