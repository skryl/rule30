import Rule30.PentaTollSwiftRayPrefix
import Rule30.PentaTollSwiftRayGate

/-! Every ordinary pickup ignores the two rightmost members of
its light cone at any lookback of at least twelve ticks. This is
a local dependence statement. Correlated values can still agree. -/
namespace Rule30.Penta.Toll.Swift.Ray
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5000

def Cut (x : Row) := Has (step x) 209 13 0xa82 ∨ Has x 208 22 0x1a487d

theorem cut {x : Row} {q : Bool} (h : Framed x q) : Cut (run x 69181) := by
  cases q with
  | false =>
    have e := ready0 h
    rw [show 69182=69181+1 by decide,run] at e
    exact .inl e
  | true => exact .inr (ready1 h)

theorem blocked {x y : Row} {t n : Nat} (c : Cut (run x (t+n)))
    (h : Same (run x t) y (231+n)) :
    run x (t+n+12) 220=run y (n+12) 220 := by
  have a := h.after n
  rw [←run_add,show (231:Int)+↑n-↑n=231 by omega] at a
  rw [run_add x (t+n) 12,run_add y n 12]
  exact unchanged a c

/-- An intervention on the outer two cells or anywhere farther
east is invisible. The inner edge begins one cell to their west. -/
theorem invisible {x y : Row} {u t : Nat} (c : Cut (run x (u-12))) (a : t+12≤u)
    (h : ∀i : Int,i<219+↑(u-t:Nat) → run x t i=y i) :
    run x u 220=run y (u-t) 220 := by
  let n := u-t-12
  have z : t+n=u-12 := by unfold n;omega
  rw [←z] at c
  have b : Same (run x t) y (231+n) := fun i l => h i (by unfold n at l;omega)
  have g := blocked c b
  rwa [show t+n+12=u by omega,show n+12=u-t by omega] at g

/-- The bound is sharp on the higher phase. With the first 22
cells fixed the cell two inside the right edge gives the answer,
inverted, independently of the farther eastern continuation. -/
theorem sensitive {x y : Row} (h : Framed x true)
    (b : Same (run x 69181) y 230) (e : run x 69181 230≠y 230) :
    run x 69193 220≠run y 12 220 := by
  have d := ready1 h
  have f : Has y 208 22 0x1a487d := fun i l => (d i l).trans (b _ (by omega))
  rw [show 69193=69181+12 by decide,run_add,high d,high f]
  exact fun v => e (Bool.not_inj v)

end Rule30.Penta.Toll.Swift.Ray
