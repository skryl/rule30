import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityReceiver

/-! One zero after the payload fixes the third incoming
cell. The delayed comparison then also supplies a NOR gate
alongside the controlled XOR and the old memory bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)

variable {x y : Row} {v b : Bool} {k t : Nat}

theorem switch (e : Waiting x v y k b) (l : t≤4*k) :
    ray x (t+1) (front k (t+1)-2)=(!ray x t (front k t-2)) := by
  rw [Carrier.advance,
    show front k (t+1)-2-2=front k t-2 by unfold front;omega,
    show front k (t+1)-2=front k t by unfold front;omega,pilot e l]
  simp [localRule]

theorem carriedPad (e : Waiting x v y k b) (p : x (upper k-2)=false)
    (n : Nat) (l : 2*n≤4*k) : ray x (2*n) (front k (2*n)-2)=false := by
  induction n with
  | zero => simpa [ray,Rule30.run,front] using p
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,switch e (by omega),switch e (by omega),
      Bool.not_not,ih (by omega)]

theorem pad (e : Waiting x v y k b) (p : x (upper k-2)=false) :
    ray x (4*k) (-3)=false := by
  have f := carriedPad e p (2*k) (by omega)
  rw [show 2*(2*k)=4*k by omega,show front k (4*k)= -1 by unfold front upper;omega] at f
  exact f

theorem cone5 {x y : Row} (h : ∀j : Int,-3≤j → j≤8 → x j=y j) (t : Nat)
    (j : Int) (l : -3+2*↑t≤j) (r : j≤8) : ray x t j=ray y t j := by
  induction t generalizing j with
  | zero => simpa [ray,Rule30.run] using h j (by omega) r
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,
      ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) r]

theorem clear (e : Waiting x v y k b) (p : x (upper k-2)=false) :
    ray x (arrival k) 5=true := by
  have h (j : Int) (l : -3≤j) (r : j≤8) : ray x (4*k) j=contact v b j := by
    by_cases a : j= -3
    · subst j
      rw [pad e p];cases v <;> cases b <;> decide
    exact meet e j (by omega) r
  rw [arrival,Carrier.add,cone5 h 4 5 (by decide) (by decide)]
  cases v <;> cases b <;> decide +kernel

theorem data (e : Waiting x v y k b) (p : x (upper k-2)=false) :
    ray x (arrival k+2) 9=b := by
  obtain ⟨a,c,_⟩ := write e
  have z : ray x (arrival k+1) 7=false := by
    rw [Carrier.advance,show (7:Int)-2=5 by decide,clear e p,(read e).2.1]
    simp [localRule]
  rw [show arrival k+2=arrival k+1+1 by omega,Carrier.advance,
    show (9:Int)-2=7 by decide,show (9:Int)-1=8 by decide,z,a,c]
  simp [localRule]

theorem nor (e : Waiting x v y k b) (p : x (upper k-2)=false) :
    ray x (arrival k+3) 11=(!(v || b)) := by
  rw [show arrival k+3=arrival k+2+1 by omega,Carrier.advance,
    show (11:Int)-2=9 by decide,show (11:Int)-1=10 by decide,data e p,compare e,(receiving e).1]
  cases v <;> cases b <;> decide

theorem padding (v : Bool) (w : Tape) (y : Row) (k : Nat) :
    prepare v w y (upper k-2)=false := by
  rw [prepare,if_pos (by unfold upper;omega),field,
    show (-1-(upper k-2)).toNat=8*k+2 by unfold upper;omega,
    show (8*k+2)%8=2 by omega]
  cases w ((8*k+2)/8) <;> simp

theorem result (v : Bool) (w : Tape) (y : Row) (g : First w k b) :
    let z := prepare v w y
    Fires z (4*k+5) ∧ ray z (4*k+5) 8=b ∧ ray z (4*k+5) 10=(!v) ∧
      ray z (4*k+6) 10=(v == b) ∧ ray z (4*k+6) 12=v ∧
      ray z (4*k+7) 11=(!(v || b)) ∧ ray z (4*k+7) 12=(v ^^ b) ∧ ray z (4*k+7) 13=v := by
  obtain ⟨f,h,d,q⟩ := first v y g
  have e := launch g v y
  exact ⟨f,h,d,q,(receiving e).2.1,nor e (padding _ _ _ _),toggle e⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
