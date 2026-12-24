import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderWake

/-! A putative short return would make two spatial windows coincide
by pigeonhole. Pull that match west until the lead of the terminal
operation would have to agree with the wall. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
open Carrier (ray Agree)
variable {x : Row} {q : Bool} {p : Nat}

theorem separate (h : valid x [] q) (pos : 0<p) :
    ¬Agree (↑(cap p)) x (view x p) := by
  intro g
  obtain ⟨i,j,l,b,e⟩ := duplicate (fun n => shift x (14*↑n)) (10*p)
  simp only [shift] at e
  have r := retreat g pos (i:=(14:Int)*↑i) (j:=(14:Int)*↑j) (by omega) (by omega)
    (fun k a z => e k a (by omega)) (14*j+1)
  have a : Agree 0 x terminal := h.1
  rw [a _ (by omega),a _ (by omega),show 14*↑j-↑(14*j+1:Nat)=(-1:Int) by omega,
    terminal,if_neg (by omega),periodic _ (-1) (by omega)] at r
  exact (show wall (-1)≠terminal (-1) by decide) r

theorem localAge (h : valid x [] q) (n : Nat) (pos : 0<p) :
    ¬Agree (↑(cap p)) (view x n) (view x (n+p)) := by
  rw [←plus]
  exact separate (endless h n) pos

theorem terminalAgree (h : valid x [] q) (n p : Nat) :
    Agree 0 (view x n) (view (view x p) n) := by
  rw [plus]
  intro j g
  exact ((endless h n).1 j g).trans ((endless h (p+n)).1 j g).symm

theorem inside (h : valid x [] q) (p t : Nat) :
    Agree (2*↑(t/5:Nat)) (ray x t) (ray (view x p) t) := by
  let n := t/5
  have f : Agree (2*↑n) (ray x (5*n)) (ray (view x p) (5*n)) := by
    intro j g
    have a := terminalAgree h n p (j-2*↑n) (by omega)
    change ray x (5*n) (2*↑n+(j-2*↑n))=ray (view x p) (5*n) (2*↑n+(j-2*↑n)) at a
    rwa [show (2:Int)*↑n+(j-2*↑n)=j by omega] at a
  have a := f.after (t-5*n)
  rw [←Carrier.add,←Carrier.add,show 5*n+(t-5*n)=t by unfold n;omega] at a
  exact a

theorem outside (h : valid x [] q) (pos : 0<p) (t : Nat) :
    ¬Agree (2*↑(t/5:Nat)+2+↑(cap p)) (ray x t) (ray (view x p) t) := by
  intro a
  obtain ⟨n,e⟩ : ∃ n : Nat,n=t/5+1 := ⟨_,rfl⟩
  have r := a.after (5*n-t)
  rw [←Carrier.add,←Carrier.add,show t+(5*n-t)=5*n by omega] at r
  have g : ¬Agree (↑(cap p)) (view x n) (view (view x p) n) := by
    rw [plus,Nat.add_comm p n]
    exact localAge h n pos
  apply g
  intro j l
  change ray x (5*n) (2*↑n+j)=ray (view x p) (5*n) (2*↑n+j)
  exact r _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
