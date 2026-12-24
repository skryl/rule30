import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankControl
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepTag

/-! The comparison and deep report each load a literal tap selected
at arbitrary rank. The western preparation knows the choice of rank
and lower bits but receives the result only from the physical source. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray)

def clockPort (a b : Nat) := start [Order.compare a b]

def sourceRow (a b : Nat) := Latch.row [Order.compare a b] false false

def compare (a b d n : Nat) (w : Nat → Bool) :=
  row (route (clockPort a b) d) (sourceRow a b) n w

theorem sent (a b : Nat) :
    (clockPort a b).sends (sourceRow a b) (decide (a≤b)) := by
  have g := (initialPort [Order.compare a b] false false).1
  rw [show eval false [Order.compare a b]=decide (a≤b) from compareNext _ _] at g
  exact g

theorem compared (a b d n : Nat) (w : Nat → Bool) :
    installed (compare a b d n w) (route (clockPort a b) d).time n w (decide (a≤b)) :=
  load (delivered (sent a b) d) n w

theorem shared (a b d n : Nat) (w : Nat → Bool) :
    let t := (route (clockPort a b) d).time
    Agree (-displacement t n) (compare a b d n w) (compare b a d n w) := by
  dsimp only
  rw [compare,compare,clockPort,clockPort,samePort b a]
  exact independent _ _ _ _ _

theorem fixed (a b d n : Nat) (w : Nat → Bool) :
    let c := route (clockPort a b) d
    let y := compare a b d n w
    (∀i : Int,i≤ -28*↑c.time → y i=Carrier.background i) ∧
    (∀i : Int,max 0 (c.distance+2)-displacement c.time n<i → y i=false) :=
  ⟨west (compared a b d n w),eastBlank (Latch.east _ _ _) _ _ _⟩

theorem loadedComparison (a b d n : Nat) (w : Nat → Bool) :
    let t := (route (clockPort a b) d).time
    let y := compare a b d n w
    (∀i : Nat,i<n → ray y t (tap i)=w i) ∧ ray y t (tap n)=decide (a≤b) ∧
    (∀u : Nat,ray y (t+u+1) (↑(tap n)+2)=(!get y t n u)) ∧
    ∀j s : Nat,∃m v : Nat,n<m ∧ j<dest y t m ∧ s≤v ∧
      independentGate y (tap n) (dest y t m) (span n) (span m) v := by
  have h := compared a b d n w
  exact ⟨lower h,h.2.1,readEach h,everyRank h⟩

theorem opposite (a b : Nat) (l : a<b) (d n : Nat) (w : Nat → Bool) (u : Nat) :
    let t := (route (clockPort a b) d).time
    let x := compare a b d n w
    let y := compare b a d n w
    get x t n u≠get y t n u ∧
      ∀j : Int,↑(tap n)≤j+1 → ¬samePair x y (t+u) (t+u) j ((j-↑(tap n)).toNat+1) := by
  have f := compared a b d n w
  have g := compared b a d n w
  have r : clockPort b a=clockPort a b := samePort b a
  rw [r,decide_eq_false (by omega)] at g
  rw [decide_eq_true (by omega)] at f
  refine ⟨?_,observed f g u⟩
  intro v
  have z := persist f g u
  rw [v,Bool.xor_self] at z
  contradiction

def deepRow (d n : Nat) (w : Nat → Bool) (e : Bool) :=
  row (Deep.path Deep.origin d) (High.pins true true true false e) n w

theorem recovered (d n : Nat) (w : Nat → Bool) (e : Bool) :
    installed (deepRow d n w e) (Deep.path Deep.origin d).time n w e := by
  have a := Deep.received (Deep.prepared true true true false e) d
  rw [Deep.named,High.direct] at a
  exact load a n w

theorem onePin (d n : Nat) (w : Nat → Bool) :
    let c := Deep.path Deep.origin d
    let j := c.distance+113-displacement c.time n
    (∀e : Bool,deepRow d n w e j=e) ∧
    (∀i : Int,i≠j → deepRow d n w false i=deepRow d n w true i) := by
  let c := Deep.path Deep.origin d
  have a : 0<c.distance := by rw [show c.distance=448*↑d+58 from Deep.place d];omega
  constructor
  · intro e
    change row c _ n w (c.distance+113-displacement c.time n)=e
    rw [copy _ _ _ _ _ (by omega),
      show displacement c.time n+(c.distance+113-displacement c.time n)-c.distance=113 by omega]
    rfl
  intro i l
  by_cases b : i≤ -displacement c.time n
  · exact independent c _ _ n w i b
  rw [deepRow,deepRow,copy _ _ _ _ _ (by change 0<displacement c.time n+i;omega),
    copy _ _ _ _ _ (by change 0<displacement c.time n+i;omega)]
  exact High.independent _ _ _ _ _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
