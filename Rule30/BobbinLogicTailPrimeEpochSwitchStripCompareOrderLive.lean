import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderRecurring

/-! Both the comparison answer and the arbitrarily deep recurring
gates occur on the original Rule 30 orbit, with no edits or reloads. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
open Carrier (ray)

private theorem moving {x : Row} {p t : Nat} {i : Int} (n : Nat) (r : Int)
    (h : firing (shift (ray x n) r) p t i) : firing x p (n+t) (r+i) := by
  simp only [firing,translate,←Carrier.add,shift] at h
  rw [show n+(5*p+t)=5*p+(n+t) by omega,show n+(5*p+(t+1))=5*p+(n+t+1) by omega,
    show n+(t+1)=n+t+1 by omega,show r+(2*↑p+i)=2*↑p+(r+i) by omega,
    show r+(i-1)=r+i-1 by omega,show r+(i-2)=r+i-2 by omega] at h
  refine ⟨?_,h.2⟩
  intro k l
  have v := h.1 (k-r) (by omega)
  rwa [show r+(k-r)=k by omega,show r+(2*↑p+(k-r))=2*↑p+k by omega] at v

theorem placed {x : Row} {p t z : Nat} {i : Int} (n : Nat) (r : Int)
    (h : relay (shift (ray x n) r) p t z i) : relay x p (n+t) (n+z) (r+i) := by
  obtain ⟨a,f,g⟩ := h
  refine ⟨by omega,?_,?_⟩
  · intro u l b
    have v := moving n r (f (u-n) (by omega) (by omega))
    rwa [Nat.add_sub_of_le (by omega)] at v
  simp only [shut,translate,←Carrier.add,shift] at g
  rwa [show n+(5*p+z)=5*p+(n+z) by omega,show n+(5*p+(z+1))=5*p+(n+z+1) by omega,
    show n+(z+1)=n+z+1 by omega,show r+(2*↑p+i)=2*↑p+(r+i) by omega,
    show r+(i-1)=r+i-1 by omega] at g

theorem live (cs : List Cell) (q : Bool) (d : Nat) :
    let ys := complete cs
    let x := initial cs q
    let n := ticks ys
    let r := 2*(ys.length:Int)
    (∀m : Nat, ray x (n+5*m) (r+2*↑m+1)=flip (eval q cs) m) ∧
    ∃p j a b : Nat,0<p ∧ p%2=0 ∧ p≤2*2^(d+2) ∧ d<j ∧ j≤2+cap p ∧
      a<5 ∧ 2≤b ∧ b≤5*j+4 ∧ ∀lo,∃m : Nat,lo≤m ∧
        relay x p (n+(5*m+a)) (n+(5*m+a+b)) (r+(2*↑m+↑j)) := by
  refine ⟨finalBit cs q,?_⟩
  have z : valid (initial cs q) (complete cs++[]) q := by
    rw [List.append_nil]
    exact start _ _
  obtain ⟨p,j,a,b,pos,v,l,g,f,w,m,h,y⟩ := recurring (prefixRun z) d
  refine ⟨p,j,a,b,pos,v,l,g,f,w,m,h,?_⟩
  intro lo
  obtain ⟨k,u,s⟩ := y lo
  rw [checkpoint] at s
  exact ⟨k,u,placed (x:=initial cs q) (ticks (complete cs)) ((2:Int)*↑(complete cs).length) s⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
