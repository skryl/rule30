import Rule30.CouplerStripeBankWindowMark

/-! An unchanged western receiver and an unchanged two-cell history force the same origin, including when the later request names a different rank. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x y : Row} {t u : Nat}

def quiet (x y : Row) (t : Nat) :=
  ∀s<t,Bridge.pair (Bridge.east x s)=Bridge.pair (Bridge.east y s)

theorem same (h : Agree 0 x y) (q : quiet x y t) :
    Agree 0 (Bridge.east x t) (Bridge.east y t) := by
  induction t with
  | zero => rwa [Bridge.zero,Bridge.zero]
  | succ t ih =>
    have e := q t (by omega)
    rw [Bridge.pair,Bridge.pair,Prod.mk.injEq] at e
    have g (i : Int) (l : i≤2) : Bridge.east x t i=Bridge.east y t i := by
      by_cases p : i≤0
      · exact ih (fun s z => q s (by omega)) i p
      rcases show i=1 ∨ i=2 by omega with rfl|rfl
      · exact e.1
      exact e.2
    intro i l
    rw [Bridge.stepEast,Bridge.stepEast,g _ (by omega),g _ (by omega),g _ (by omega)]

theorem growing (h : Agree 0 x y) (q : quiet x y t) (a : t≤u) :
    Agree (2*↑t) (ray x u) (ray y u) := by
  have g : Agree (2*↑t) (ray x t) (ray y t) := by
    intro i l
    have r := same h q (i-2*↑t) (by omega)
    rw [Bridge.east,Bridge.east,shift,shift,show 2*↑t+(i-2*↑t)=i by omega] at r
    exact r
  have f := g.after (u-t)
  rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le a] at f

variable {n m : Nat} {w z : Nat → Bool} {r s : Bool}

theorem fixed (h : Agree 0 x y) (q : quiet x y t) (e : t≤u)
    (a : installed (shift x (displacement t n)) t n w r)
    (b : installed (shift y (displacement u m)) u m z s) :
    displacement t n=displacement u m := by
  have g := marked a e
  have k := marked b (Nat.le_refl _)
  rw [translate] at g k
  have f := growing h q e
  have l : displacement t n<2*↑t := by
    have v : 1<tap n := Bridge.Bank.inside Bridge.Bank.defect _
    unfold displacement
    omega
  by_cases d : displacement u m<2*↑t
  · exact unique g k f l d
  exact False.elim (less g k (fun i p => f i (by omega)) (by omega))

theorem distance (h : Agree 0 x y) (q : quiet x y t) (e : t≤u)
    (a : installed (shift x (displacement t n)) t n w r)
    (b : installed (shift y (displacement u m)) u m z s) :
    tap m=tap n+2*(u-t) := by
  have g := fixed h q e a b
  unfold displacement at g
  omega

end Rule30.WriteChain.Bank.Window
