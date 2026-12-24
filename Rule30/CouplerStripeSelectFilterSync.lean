import Rule30.CouplerStripeSelectFilterProgram

/-! In the east-moving frame, two histories with equal first symbols and equal ORs of the first two symbols have identical action on the entire western word. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Carrier (Agree)
open Strip.Head.Train.Compare.Order

variable {x y : Row} {t : Nat}

theorem protect (p : Agree 0 x y) (e : ∀i,i<t → trace x i=trace y i) :
    Agree 0 (right x t) (right y t) := by
  induction t with
  | zero => simpa using p
  | succ t ih =>
    have w := ih (fun i h => e i (by omega))
    have b := e t (by omega)
    rw [trace,trace,fold,fold,Prod.mk.injEq] at b
    intro i l
    rcases (show i=0 ∨ i= -1 ∨ i≤ -2 by omega) with rfl|rfl|a
    · rw [Switch.Register.advance,Switch.Register.advance,w 0 (by decide),
        Int.zero_add,Int.zero_add,b.2]
    · rw [Switch.Register.advance,Switch.Register.advance,w _ (by decide),w _ (by decide),
        show (-1:Int)+2=1 by decide,b.1]
    rw [Switch.Register.advance,Switch.Register.advance,
      w _ l,w _ (by omega),w _ (by omega)]

theorem eastRight (x : Row) (t : Nat) : Bridge.east x t=right x t := by
  funext i
  rw [Bridge.site,right,Int.add_comm]

def joined (y : Row) (t : Nat) (v x : Row) :=
  Bridge.join (Bridge.line v 0) y t x 0

theorem copy (y : Row) (t : Nat) (v x : Row) (u : Nat) (i : Int) (l : 0<i) :
    right (joined y t v x) u i=right x u i := by
  rw [←eastRight,←eastRight]
  apply Bridge.suffix _ u i l
  intro j b
  rw [joined,Bridge.join,if_neg (by omega),Int.sub_zero]

theorem past (y : Row) {v : Row} (h : ∀i,i<t → trace x i=trace v i) :
    Agree 0 (right (joined y t v x) t) y := by
  have a : Agree 0 (right (joined y t v v) t) y := by
    rw [←eastRight]
    exact Bridge.arrive (c:=Bridge.line v 0)
      (fun j u => if_pos u) (fun i _ => Bridge.follows _ _ _ _ _ _)
  have w : Agree 0 (joined y t v x) (joined y t v v) := by
    intro i l
    rw [joined,joined,Bridge.join,Bridge.join,if_pos l,if_pos l]
  have z : ∀i,i<t → trace (joined y t v x) i=trace (joined y t v v) i := by
    intro i u
    rw [trace,trace,copy _ _ _ _ _ 1 (by decide),copy _ _ _ _ _ 2 (by decide),
      copy _ _ _ _ _ 1 (by decide),copy _ _ _ _ _ 2 (by decide)]
    exact h _ u
  exact fun i l => (protect w z i l).trans (a i l)

end Rule30.WriteChain.Select.Filter
