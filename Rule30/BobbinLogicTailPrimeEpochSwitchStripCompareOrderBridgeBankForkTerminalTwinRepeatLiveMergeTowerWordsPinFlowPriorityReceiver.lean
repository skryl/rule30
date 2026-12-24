import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityAlarm

/-! The comparison itself feeds a second physical write.
A bounded cone calculation permits arbitrary higher cells,
including the old states of the second receivers. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)

def cap (v a b c d : Bool) :=
  1+2*(Fanout.seed v+512+1024*a.toNat+2048*b.toNat+4096*c.toNat+8192*d.toNat)

def receiver (v a b c d : Bool) := Order.shift (tape (cap v a b c d)) 1

theorem literal : ∀v a b c d : Bool,
    let r := receiver v a b c d
    r (-1)=true ∧ (∀i : Fin 9,r i.val=Fanout.patch v i.val) ∧ r 9=true ∧
    r 10=a ∧ r 11=b ∧ r 12=c ∧ r 13=d := by decide +kernel

theorem outputs : ∀v a b c d : Bool,
    let r := receiver v a b c d
    ray r 6 11=(!v) ∧ ray r 6 12=v ∧ ray r 6 13=true := by
  have h : ∀v a b c d : Bool,
      let r := evolve (cap v a b c d) 6
      r.testBit 12=(!v) ∧ r.testBit 13=v ∧ r.testBit 14=true := by decide +kernel
  intro v a b c d
  dsimp only
  rw [receiver,Order.translate,Order.shift,Order.shift,Order.shift]
  exact ⟨(atRay _ _ 12).trans (h v a b c d).1,(atRay _ _ 13).trans (h v a b c d).2.1,
    (atRay _ _ 14).trans (h v a b c d).2.2⟩

theorem cone13 {x y : Row} (h : ∀j : Int,-1≤j → j≤13 → x j=y j) (t : Nat)
    (j : Int) (l : -1+2*↑t≤j) (r : j≤13) : ray x t j=ray y t j := by
  induction t generalizing j with
  | zero => simpa [ray,Rule30.run] using h j (by omega) r
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,
      ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) r]

variable {x y : Row} {v b : Bool} {k : Nat}

theorem receiving (e : Waiting x v y k b) :
    let t := arrival k+2
    ray x t 11=(!v) ∧ ray x t 12=v ∧ ray x t 13=true := by
  let z := ray x (4*k)
  let r := receiver v (z 10) (z 11) (z 12) (z 13)
  have h (j : Int) (l : -1≤j) (u : j≤13) : z j=r j := by
    have f := literal v (z 10) (z 11) (z 12) (z 13)
    by_cases a : j= -1
    · subst j;exact (arrived e).2.trans f.1.symm
    by_cases d : j≤8
    · have g : r ↑j.toNat=Fanout.patch v ↑j.toNat := f.2.1 ⟨j.toNat,by omega⟩
      rw [show (↑j.toNat:Int)=j by omega] at g
      exact (rest e j (by omega) d).trans g.symm
    have w : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases w with rfl|rfl|rfl|rfl|rfl
    · exact (waiting e (t:=4*k) (by unfold arrival;omega)).trans f.2.2.1.symm
    · exact f.2.2.2.1.symm
    · exact f.2.2.2.2.1.symm
    · exact f.2.2.2.2.2.1.symm
    exact f.2.2.2.2.2.2.symm
  dsimp only
  rw [show arrival k+2=4*k+6 by unfold arrival;omega,Carrier.add,
    cone13 h 6 11 (by decide) (by decide),cone13 h 6 12 (by decide) (by decide),
    cone13 h 6 13 (by decide) (by decide)]
  exact outputs _ _ _ _ _

theorem toggle (e : Waiting x v y k b) :
    ray x (arrival k+3) 12=(v ^^ b) ∧ ray x (arrival k+3) 13=v := by
  obtain ⟨p,q,r⟩ := receiving e
  rw [show arrival k+3=arrival k+2+1 by omega,Carrier.advance x (arrival k+2) 12,Carrier.advance x (arrival k+2) 13,
    show (12:Int)-2=10 by decide,show (12:Int)-1=11 by decide,show (13:Int)-2=11 by decide,
    show (13:Int)-1=12 by decide,compare e,p,q,r]
  cases v <;> cases b <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
