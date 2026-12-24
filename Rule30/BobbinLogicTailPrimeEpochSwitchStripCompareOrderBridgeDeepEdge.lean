import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeep

/-! Just before the rendezvous the terminal phases differ at
deep sites, but both pairs seen by the receiver are still common. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Carrier (Agree ray)
open High (Exact Block shape entry answer push)

private theorem propagate {x : Row} {b : Block} {u : Commands.Op}
    (g : Agree 0 x terminal) (n : Nat) (r : head (ray terminal n)=u)
    (h : Exact (ray x n) b) : Exact (ray x (n+1)) (push b u) := by
  rw [Carrier.add]
  apply High.carried h
  rw [head,g.after n _ (by decide),g.after n _ (by decide)]
  exact r

private def three (u : Bool) :=
  push (push (push (shape (entry u)) (false,false)) (false,true)) (false,true)

private def four (u : Bool) := push (three u) (true,true)

theorem lastPairs {x : Row} {q u : Bool} (h : valid x [] q)
    (g : Exact x (shape (entry u))) :
    pair (shift (ray x 3) 108)=(true,true) ∧ pair (shift (ray x 4) 110)=(false,false) := by
  have f : Agree 0 x terminal := h.1
  have a : Exact (ray x 0) (shape (entry u)) := by
    rw [show ray x 0=x by funext k;simp [ray,Rule30.run]]
    exact g
  have z1 := propagate (u:=(false,false)) f 0 rfl a
  have z2 := propagate (u:=(false,true)) f 1 rfl z1
  have z3 : Exact (ray x 3) (three u) := propagate (u:=(false,true)) f 2 rfl z2
  have z4 : Exact (ray x 4) (four u) := propagate (u:=(true,true)) f 3 rfl z3
  have test (b : Bool) :
      109<(three b).width ∧ 111<(four b).width ∧
      ((three b).word.testBit 108,(three b).word.testBit 109)=(true,true) ∧
      ((four b).word.testBit 110,(four b).word.testBit 111)=(false,false) :=
    by decide +revert +kernel
  obtain ⟨h3,h4,c,d⟩ := test u
  rw [←c,←d]
  exact ⟨Prod.ext (z3 108 (by omega)) (z3 109 h3),Prod.ext (z4 110 (by omega)) (z4 111 h4)⟩

theorem slide (x : Row) (k : Int) (m t : Nat) :
    line x k (5*m+t)=pair (shift (ray (Wake.view x m) t) (8*↑m+2*↑t-k)) := by
  rw [line,pair,pair,slice,slice,Wake.view,translate,←Carrier.add,shift,shift,shift,shift]
  congr 2 <;> omega

theorem edge {x : Row} (h : record x) :
    line x 58 103=(true,true) ∧ line x 58 104=(false,false) := by
  have a := lastPairs (x:=Wake.view x 20) (endless h.1 20)
    (phase h 20 (by decide) (by decide))
  rw [show (103:Nat)=5*20+3 by decide,show (104:Nat)=5*20+4 by decide,
    slide,slide,
    show 8*↑(20:Nat)+2*↑(3:Nat)-58=(108:Int) by decide,
    show 8*↑(20:Nat)+2*↑(4:Nat)-58=(110:Int) by decide]
  exact a

theorem sync {x y : Row} (hx : record x) (hy : record y) (t : Nat) (l : t<105) :
    line x 58 t=line y 58 t := by
  by_cases u : t=104
  · subst t;exact (edge hx).2.trans (edge hy).2.symm
  by_cases v : t=103
  · subst t;exact (edge hx).1.trans (edge hy).1.symm
  rw [line,line,pair,pair,slice,slice,slice,slice]
  by_cases e : 20≤t
  · have c := commonRay hx hy t e
    exact Prod.ext (c _ (by omega)) (c _ (by omega))
  have c : Agree 0 x y := fun i b => (hx.1.1 i b).trans (hy.1.1 i b).symm
  exact Prod.ext (c.after t _ (by omega)) (c.after t _ (by omega))

theorem recovery {x : Row} (h : record x) (k : Nat) : record (Wake.view x (8*k)) := by
  by_cases z : k=0
  · subst k;rw [Nat.mul_zero,Wake.zero];exact h
  have v := endless h.1 (8*k)
  rw [flip,decide_eq_false (by omega),Bool.xor_false] at v
  refine ⟨v,High.shrink (digit h _ (by omega)) ?_⟩
  have g (p : Fin 8) : High.count p (8*k-4)=High.count p 4 := by
    apply Fin.ext
    change (p.val+(8*k-4))%8=(p.val+4)%8
    omega
  rw [g]
  exact (show ∀a : Bool,High.showsBlock (shape (High.count (entry a) 4)) High.field=true
    by decide +kernel) _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
