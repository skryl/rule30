import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighPins

/-! Every earlier comparison program reaches an ordinary binary
carry into the generated third digit. The common start bound does
not depend on the comparison answers. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (ray)

theorem place (x : Row) (n : Nat) (i : Int) (m : Nat) :
    Wake.view (shift (ray x n) i) m=shift (ray x (n+5*m)) (i+2*↑m) := by
  funext j
  rw [Wake.view,translate,←Carrier.add,shift,shift,shift,Int.add_assoc]

private theorem increment {x : Row} {n : Nat} {i : Int} {p : Fin 8} {q : Bool}
    (h : valid (shift (ray x n) i) [] q) (g : Exact (shift (ray x n) i) (shape p)) :
    acts x n i := by
  have u := visible g
  have f := visible (shrink (one h g) (checkStep p))
  rw [place] at f
  have a : sample (ray x n) i=digits p := by
    simpa only [sample,shift,Int.zero_add] using u
  have b : sample (ray x (n+5)) (i+2)=digits (p+1) := by
    simpa only [sample,shift,Int.zero_add,Nat.mul_one,Int.natCast_one,Int.mul_one] using f
  rw [acts,a,b]
  exact update p

theorem after {x : Row} {n m : Nat} {i : Int} {q s : Bool}
    (h : Latch.ready (shift (ray x n) i) q s) (l : 115≤m) :
    acts x (n+5*m) (i+2*↑m) := by
  have b : delay q s+4≤m := by have a := (zero q s).1;unfold delay;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨a,_,f⟩ := generated h
  have g := counter (x:=Wake.view (Wake.view (shift (ray x n) i) (delay q s)) 4) (endless a 4) f k
  rw [Wake.plus _ _ 4,Wake.plus,place] at g
  have v := endless h.1 (delay q s+4+k)
  change valid (Wake.view (shift (ray x n) i) (delay q s+4+k)) [] _ at v
  rw [place] at v
  exact increment v g

theorem live (cs : List Cell) (q s : Bool) (m : Nat) (l : 115≤m) :
    let x := Latch.row cs q s
    let t := Latch.launch cs+5*m
    let i := Latch.place cs+2*↑m
    let u := Latch.state (eval q cs) s m
    Latch.acts x t i u.1 u.2 ∧ acts x t i ∧
      ray x (t+5) (i+2+111)=(ray x t (i+111) ^^ (u.1 && u.2)) := by
  have h := Latch.live cs q s m
  have f := after (Latch.arrives cs q s) l
  refine ⟨h,f,?_⟩
  rw [acts,sample,sample,h.1,h.2.2.2.1] at f
  exact congrArg (fun u : Triple => u.2.2) f

theorem control (a b c d : Nat) (s : Bool) (n : Nat) :
    let cs := Latch.tests a b c d
    let t := Latch.launch cs+5*(116+4*n)
    let i := Latch.place cs+2*↑(116+4*n:Nat)
    let x := Latch.row cs false s
    let r := ray x t (i+111)
    ray x (t+5) (i+2+111)=(r ^^ ((decide (a≤b) && decide (d<c)) && s)) := by
  have h := (live (Latch.tests a b c d) false s (116+4*n) (by omega)).2.2
  have f (v : Bool) : Latch.state v s (116+4*n)=(v,s) := by
    rw [show 116+4*n=0+4*(29+n) by omega,Latch.periods]
    rfl
  rw [Latch.result,f] at h
  exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
