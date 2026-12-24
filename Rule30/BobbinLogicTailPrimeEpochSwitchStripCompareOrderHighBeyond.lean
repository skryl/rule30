import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighUse

/-! The recurring deeper changes still occur at equal phases
of all three observed bits. The counter does not determine the
whole wake. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (Agree ray)

private theorem matched {x : Row} {q : Bool} {p j a m z : Nat} {v : Fin 8}
    (h : valid x [] q) (g : Exact x (shape v)) (l : 113<j) (b : a<5)
    (r : Wake.relay x p (5*m+a) z (2*↑m+↑j)) : p%8=0 := by
  have u := (r.2.1 (5*m+a) (Nat.le_refl _) (by have := r.1;omega)).1
  have f : Agree (2*↑m+113) (ray x (5*m+a)) (ray (Wake.view x p) (5*m+a)) :=
    fun k t => (u k (by omega)).trans (Wake.later _ _ _ _).symm
  have w := f.after (5-a)
  rw [←Carrier.add,←Carrier.add,show 5*m+a+(5-a)=5*(m+1) by omega] at w
  have eq (k : Int) (s : k≤111) :
      Wake.view x (m+1) k=Wake.view x (m+1+p) k := by
    have y := w (2*↑(m+1:Nat)+k) (by omega)
    rw [Wake.later,show 5*p+5*(m+1)=5*(m+1+p) by omega,
      show 2*↑p+(2*↑(m+1:Nat)+k)=(2:Int)*↑(m+1+p:Nat)+k by omega] at y
    exact y
  have same : digits (count v (m+1))=digits (count v (m+1+p)) := by
    rw [←visible (counter h g _),←visible (counter h g _),sample,sample,
      eq _ (by decide),eq _ (by decide),eq _ (by decide)]
  have inj : ∀a b : Fin 8,digits a=digits b → a=b := by decide +kernel
  have k := congrArg Fin.val (inj _ _ same)
  change (v.val+(m+1))%8=(v.val+(m+1+p))%8 at k
  omega

theorem beyond {x : Row} {q : Bool} {v : Fin 8}
    (h : valid x [] q) (g : Exact x (shape v)) (d : Nat) :
    ∃p j a b : Nat,0<p ∧ p%8=0 ∧ d<j ∧ 113<j ∧ a<5 ∧ 2≤b ∧
      ∀lo,∃m : Nat,lo≤m ∧
        Wake.relay x p (5*m+a) (5*m+a+b) (2*↑m+↑j) := by
  obtain ⟨p,j,a,b,pos,_,_,l,_,u,t,_,f⟩ := Wake.recurring h (d+113)
  obtain ⟨m,_,s⟩ := f 0
  exact ⟨p,j,a,b,pos,matched h g (by omega) u s,by omega,by omega,u,t,f⟩

theorem always {x : Row} {n : Nat} {i : Int} {q s : Bool}
    (h : Latch.ready (shift (ray x n) i) q s) (d : Nat) :
    let k := delay q s+4
    ∃p j a b : Nat,0<p ∧ p%8=0 ∧ d<j ∧ 113<j ∧ a<5 ∧ 2≤b ∧
      ∀lo,∃m : Nat,lo≤m ∧
        Wake.relay x p (n+5*k+(5*m+a)) (n+5*k+(5*m+a+b)) (i+2*↑k+(2*↑m+↑j)) := by
  obtain ⟨u,_,f⟩ := generated h
  have k : valid (Wake.view (Wake.view (shift (ray x n) i) (delay q s)) 4) [] _ :=
    endless u 4
  rw [Wake.plus,place] at f k
  obtain ⟨p,j,a,b,pos,lg,e,l,w,t,g⟩ := beyond k f d
  refine ⟨p,j,a,b,pos,lg,e,l,w,t,?_⟩
  intro lo
  obtain ⟨m,r,v⟩ := g lo
  exact ⟨m,r,Wake.placed _ _ v⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
