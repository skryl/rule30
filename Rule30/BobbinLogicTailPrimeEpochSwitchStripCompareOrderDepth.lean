import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBounds

/-! Compare two equal phases of the terminal register. The first
differing column can lie arbitrarily far east of the moving lead.
That bit passes through at least two writes and is eventually blocked. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
open Carrier (ray Agree)
variable {x : Row} {q : Bool} {p : Nat}

theorem hidden (h : valid x [] q) (n d : Nat) :
    ∃s p : Nat,n≤s ∧ 0<p ∧ p%2=0 ∧ p≤2*2^(d+2) ∧
      2*↑(s/5:Nat)+↑d+2<edge x p s := by
  obtain ⟨i,j,l,b,g⟩ := duplicate (fun i => view x (n+2*i)) (d+2)
  let m := n+2*i
  let r := 2*(j-i)
  have pos : 0<r := by unfold r;omega
  have a : Agree (↑(d+2:Nat)) (view x m) (view (view x r) m) := by
    intro k e
    by_cases f : k≤0
    · exact terminalAgree h m r k f
    rw [plus,show r+m=n+2*j by unfold r m;omega]
    exact g k (by omega) e
  refine ⟨5*m,r,by unfold m;omega,pos,by unfold r;omega,by unfold r;omega,?_⟩
  apply Int.lt_of_not_ge
  intro u
  let w := edge x r (5*m)
  have f := a (w-2*↑m) (by unfold w;omega)
  change ray x (5*m) (2*↑m+(w-2*↑m))=ray (view x r) (5*m) (2*↑m+(w-2*↑m)) at f
  rw [show 2*↑m+(w-2*↑m)=w by omega] at f
  exact (front h pos (5*m)).different f

def shut (x : Row) (p t : Nat) (i : Int) :=
  let j := 2*(p:Int)+i
  ray x t (i-1)=true ∧ ray x t i≠ray x (5*p+t) j ∧
  ray x (t+1) i=ray x (5*p+(t+1)) j

def relay (x : Row) (p t z : Nat) (i : Int) :=
  t+2≤z ∧ (∀u,t≤u → u<z → firing x p u i) ∧ shut x p z i

theorem sequence (h : valid x [] q) (pos : 0<p) {t : Nat}
    (e : edge x p t=edge x p (t+1)) (f : edge x p (t+1)=edge x p (t+2)) :
    ∃z, relay x p t z (edge x p t) := by
  obtain ⟨z,l,a,b⟩ := mustMove (fun i => (range h pos i).1) (monotone h pos) (t+2)
  have k : edge x p t=edge x p z := e.trans (f.trans a.symm)
  refine ⟨z,l,?_,?_⟩
  · intro u r m
    have g := between (monotone h pos) k u r (by omega)
    have v := between (monotone h pos) k (u+1) (by omega) (by omega)
    rw [←g]
    exact fire h pos (g.trans v.symm)
  rw [k]
  exact blocked h pos b

theorem deep (h : valid x [] q) (n d : Nat) :
    ∃p t z : Nat,∃i : Int,0<p ∧ p%2=0 ∧ p≤2*2^(d+2) ∧ n≤t ∧
      2*↑(t/5:Nat)+↑d<i ∧ relay x p t z i := by
  obtain ⟨s,p,a,pos,r,b,g⟩ := hidden h n d
  have ub (u : Nat) : edge x p u≤2*↑(u/5:Nat)+↑(2+cap p:Nat) := by
    have f := (range h pos u).2
    omega
  obtain ⟨t,l,_,k,u,v⟩ := twoSteps (monotone h pos) ub g
  obtain ⟨z,f⟩ := sequence h pos u v
  exact ⟨p,t,z,_,pos,r,b,by omega,k,f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
