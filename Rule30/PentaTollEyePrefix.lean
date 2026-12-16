import Rule30.HiddenTileHollyNineEdge
import Rule30.HiddenTileHollyPass

/-! Variant of Holly Nine's prefix certificate with a variable
goal width. We stop the first certificate exactly one cell
short of the new eastern contact. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Holly.Home.Nine.Edge (pass Prefix)
open Ruler (frame)
open Rule30.Packet (Has agree evolve)
set_option Elab.async false
variable {x : Row} {n a m w v : Nat}

def test (w v : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,a,_,_ => decide (w≤n) && agree w a v
  | t+1,n,a,m,c =>
    let keep := c &&& 7
    let next := (c >>> 3) &&& 4294967295
    pass n a m keep next &&
      test w v t (n-2+keep) (Plan.Packed.update 1 a) next (c >>> 35)

theorem reach {t c : Nat} (h : Prefix x n a m) (g : test w v t n a m c=true) :
    Has (Ruler.frame x t) 0 w v ∧
    ∀b,b<t → ∀ i : Nat,i<2 → Ruler.frame x b i=(evolve a b).testBit i := by
  induction t generalizing x n a m c with
  | zero =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [Ruler.origin]
    exact ⟨h.fixed.replace g.1 g.2,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    rw [test,Bool.and_eq_true] at g
    have e := ih (h.step g.1) g.2
    constructor
    · rw [Nat.add_comm,Ruler.add]
      exact e.1
    intro b l i q
    cases b with
    | zero =>
      have z := (of_decide_eq_true (show decide _=true from g.1)).1
      rw [Ruler.origin,evolve,h.fixed i (by omega),Int.zero_add]
    | succ b =>
      rw [Nat.add_comm b,Ruler.add,Nat.add_comm 1 b,evolve]
      exact e.2 b (by omega) i q

end Rule30.Penta.Toll.Eye
