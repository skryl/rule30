import Rule30.CouplerStripeBankWindowFixed

/-! Exactly which count changes require changing the prepared western sites. A finite witness always exists. The necessity also holds for a different loading method with the same invariants. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem iffMin (h : Link.schedule p xs d) (a b c e n : Nat) (w : Nat → Bool) :
    Agree 0 (assemble p xs d a b n w) (assemble p xs d c e n w) ↔
      min a b=min c e := by
  constructor
  · intro f
    by_cases l : min a b<min c e
    · exact False.elim (single h l f)
    by_cases k : min c e<min a b
    · exact False.elim (single h k (n:=n) (w:=w) (z:=w) (fun j v => (f j v).symm))
    omega
  intro e0 i l
  dsimp only [assemble]
  rw [Bridge.join,Bridge.join,if_pos l,if_pos l,Link.sameTime xs d _ _ _ _ e0]

theorem change (h : Link.schedule p xs d) (a b c e n : Nat) (w z : Nat → Bool)
    (l : min a b<min c e) :
    ∃i : Int,i≤0 ∧ assemble p xs d a b n w i≠assemble p xs d c e n z i := by
  apply Classical.byContradiction
  intro g
  apply single h l (n:=n) (w:=w) (z:=z)
  intro i b
  exact Classical.byContradiction fun k => g ⟨i,b,k⟩

theorem sameRank {x y : Row} {t u n : Nat} {w z : Nat → Bool} {r s : Bool}
    (h : Agree 0 x y) (q : quiet x y t) (e : t≤u)
    (a : installed (shift x (displacement t n)) t n w r)
    (b : installed (shift y (displacement u n)) u n z s) :
    t=u := by
  have v := distance h q e a b
  omega

theorem nextRank {x y : Row} {t u : Nat} {w z : Nat → Bool} {r s : Bool}
    (h : Agree 0 x y) (q : quiet x y t) (e : t≤u)
    (a : installed (shift x (displacement t 0)) t 0 w r)
    (b : installed (shift y (displacement u 1)) u 1 z s) :
    u=t+44 := by
  have v := distance h q e a b
  rw [Bridge.Bank.Shield.firstRank,Bridge.Bank.Shield.secondRank] at v
  omega

end Rule30.WriteChain.Bank.Window
