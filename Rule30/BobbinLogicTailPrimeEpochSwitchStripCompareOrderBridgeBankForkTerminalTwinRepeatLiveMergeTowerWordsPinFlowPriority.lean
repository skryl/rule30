import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSmall

/-! A repeating four-tick clock keeps one chosen old bit at
ray 8. The adjacent high bit at ray 9 announces the first
arrival by going low. The whole eastern suffix may vary. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray Agree)

def idle (v : Bool) (y : Row) : Row := fun i =>
  if i≤8 then Fanout.patch v i else if i=9 then true else y i

def upper (k : Nat) : Int := -1-8*↑k

def arrival (k : Nat) := 4*k+4

structure Waiting (x : Row) (v : Bool) (y : Row) (k : Nat) (b : Bool) : Prop where
  marker : x (upper k)=true
  payload : x (upper k-1)=b
  clear : ∀i : Int,upper k<i → x i=idle v y i

theorem west (v : Bool) (y : Row) : Agree 8 (idle v y) (Fanout.patch v) :=
  fun _ h => by rw [idle,if_pos h]

theorem negative (v : Bool) (y : Row) (t : Nat) (i : Int) (l : i<0) :
    ray (idle v y) t i=false := by
  induction t generalizing i with
  | zero =>
    have g := (west v y i (by omega)).trans (Fanout.blank v i (Or.inl l))
    simpa [ray,Rule30.run] using g
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ l]
    rfl

theorem quiet (v : Bool) (y : Row) (t : Nat) : ray (idle v y) t 7=false := by
  rw [(west v y).after t 7 (by decide)]
  cases v
  · exact Fanout.guard Fanout.clock (Nat.zero_le _)
  exact Fanout.guard (Fanout.swap Fanout.clock) (Nat.zero_le _)

theorem high (v : Bool) (y : Row) (t : Nat) : ray (idle v y) t 9=true := by
  induction t with
  | zero => simp [ray,Rule30.run,idle]
  | succ t ih =>
    rw [Carrier.advance,show (9:Int)-2=7 by decide,quiet,ih]
    simp [localRule]

theorem clock (v : Bool) (y : Row) (k : Nat) :
    Agree 9 (ray (idle v y) (4*k)) (idle v y) := by
  intro i h
  by_cases f : i=9
  · subst i;rw [high];simp [idle]
  have g := (Fanout.smallCycle v).times k i (by omega)
  rw [(west v y).after _ _ (by omega),west _ _ _ (by omega)]
  rw [Nat.zero_add] at g
  exact g.trans (by simp [ray,Rule30.run])

theorem bit (v : Bool) (y : Row) (k : Nat) : ray (idle v y) (4*k) 8=v :=
  (clock v y k 8 (by decide)).trans ((west v y 8 (by decide)).trans (Fanout.one v))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
