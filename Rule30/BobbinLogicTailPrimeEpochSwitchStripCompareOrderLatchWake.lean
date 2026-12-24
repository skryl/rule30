import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchOrbit

/-! The two-bit register continues cycling while the generated
wake performs arbitrarily deep relays. At those paired dates the
register agrees on both visits, including at the next entrance. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (Agree ray)
open Wake (relay)

theorem periods (q s : Bool) (m n : Nat) : state q s (m+4*n)=state q s m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,(cycle q s _).2,ih]

private theorem which {q s : Bool} {n p : Nat} (g : p%2=0)
    (e : (state q s n).2=(state q s (n+p)).2) : p%4=0 := by
  by_cases a : p%4=0
  · exact a
  rw [show n+p=n+4*(p/4)+2 by omega,(cycle q s _).1,periods] at e
  exact False.elim ((show ∀ b : Bool,b≠(!b) by decide) _ e)

theorem matched {x : Row} {q s : Bool} {p j a m z : Nat}
    (h : ready x q s) (l : 18<j) (b : a<5) (g : p%2=0)
    (r : relay x p (5*m+a) z (2*↑m+↑j)) : p%4=0 := by
  have u := (r.2.1 (5*m+a) (Nat.le_refl _) (by have := r.1;omega)).1
  have f : Agree (2*↑m+18) (ray x (5*m+a)) (ray (Wake.view x p) (5*m+a)) :=
    fun k t => (u k (by omega)).trans (Wake.later _ _ _ _).symm
  have w := f.after (5-a)
  rw [←Carrier.add,←Carrier.add,show 5*m+a+(5-a)=5*(m+1) by omega] at w
  have y := w (2*↑m+18) (Int.le_refl _)
  rw [Wake.later,show 5*p+5*(m+1)=5*(m+1+p) by omega,
    show 2*↑p+(2*↑m+18)=(2:Int)*↑(m+1+p:Nat)+16 by omega,
    show 2*↑m+18=(2:Int)*↑(m+1:Nat)+16 by omega] at y
  have first := (sites (forever h (m+1))).2.2.2.1
  have second := (sites (forever h (m+1+p))).2.2.2.1
  rw [Wake.view,shift] at first second
  exact which g (first.symm.trans (y.trans second))

theorem ongoing (cs : List Cell) (q s : Bool) (d : Nat) :
    let x := row cs q s
    let n := launch cs
    let r := place cs
    ∃p j a b : Nat,0<p ∧ p%4=0 ∧ d<j ∧ 18<j ∧ a<5 ∧ 2≤b ∧
      ∀lo,∃m : Nat,lo≤m ∧
        state (eval q cs) s (m+p)=state (eval q cs) s m ∧
        relay x p (n+(5*m+a)) (n+(5*m+a+b)) (r+(2*↑m+↑j)) := by
  have h := arrives cs q s
  obtain ⟨p,j,a,b,pos,g,_,l,_,u,v,_,f⟩ := Wake.recurring h.1 (d+18)
  obtain ⟨m,_,z⟩ := f 0
  have y := matched h (by omega) u g z
  refine ⟨p,j,a,b,pos,y,by omega,by omega,u,v,?_⟩
  intro lo
  obtain ⟨k,e,r⟩ := f lo
  refine ⟨k,e,?_,Wake.placed (launch cs) (place cs) r⟩
  rw [show k+p=k+4*(p/4) by omega,periods]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
