import Rule30.LampStopBorrowDoubleEdit

/-!
Physical single-site trial at any selected digit. Two ticks after
the edit the adjacent result cells read the chosen value and the
second difference. The next block begins with the computed borrows.
-/
namespace Rule30.LampStop.Borrow.Double
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {x : Row} {j p : Int} {t : Nat} {q r g h : Bool} {w : List Bool}

theorem Ready.rebase (a : Ready x j t g h w) :
    Ready (run x t) (j-↑t) 0 g h w := by
  obtain ⟨k,y,e⟩ := a
  refine ⟨?_,y,?_⟩
  · intro n l
    rw [Nat.zero_add,show j-↑t-1=j-1-↑t by omega,later]
    exact k n l
  rw [line,show j-↑t+1=j+1-↑t by omega,show j-↑t+3=j+3-↑t by omega,
    show j-↑t+5=j+5-↑t by omega,later,later,later,Nat.add_zero]
  exact e

theorem Open.signal (a : Open x p q r h w) :
    run x 1 (p+1)=(!r) ∧ run x 2 (p+1)=r ∧ run x 2 (p+2)=(r ^^ h) := by
  have k := a.observe
  simp only [line,readAt,Prod.mk.injEq] at k
  obtain ⟨_,⟨_,c⟩,d,f⟩ := k
  exact ⟨by rw [←c];congr 1;omega,by rw [←d];congr 1;omega,by rw [←f];congr 1;omega⟩

theorem intervention (j : Int) (x : Row) (g h : Bool) (u : List Bool) (q : Bool) (w : List Bool)
    (e : Bool) :
    let t := 6*u.length
    let p := j-↑t
    let a := last g u
    let b := last h (result g u)
    let y := run (load j x g h (u++q::w)) (t+1)
    let z := put y p e
    y p=(q ^^ a) ∧ z p=e ∧ (∀i,i≠p → z i=y i) ∧
    run z 1 (p+1)=(!e) ∧ run z 2 (p+1)=e ∧ run z 2 (p+2)=(e ^^ b) ∧
    Ready (run z 5) (p-6) 0 (e && !q) (b && !e) w := by
  have a := (loaded j x g h (u++q::w)).more u
  rw [Nat.zero_add] at a
  have k := a.opened
  have l := k.replace e
  have v := l.finish.rebase
  rw [show j-↑(6*u.length:Nat)-1-↑(5:Nat)=j-↑(6*u.length:Nat)-6 by omega] at v
  exact ⟨k.cell,l.cell,fun i s => by rw [put,if_neg s],l.signal.1,
    l.signal.2.1,l.signal.2.2,v⟩

end Rule30.LampStop.Borrow.Double
