import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinSource

/-! The two data-dependent signals are followed on their
leading edges. No intermediate phase, background or register
is changed to accommodate the input values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)

variable {x y : Row} {j : Int} {v : Bool}

theorem ahead (h : ∀i : Int,j<i → x i=y i) (t : Nat) (i : Int) (l : j+2*↑t<i) :
    ray x t i=ray y t i := by
  induction t generalizing i with
  | zero => simpa [ray,Rule30.run] using h i (by omega)
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem carry (h : ∀i : Int,j<i → x i=y i) (g : x j=(y j ^^ v)) (t : Nat) :
    ray x t (j+2*↑t)=(ray y t (j+2*↑t) ^^ v) := by
  induction t with
  | zero => simpa [ray,Rule30.run] using g
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,
      show j+2*↑(t+1:Nat)-2=j+2*↑t by omega,ih,
      ahead h t (j+2*↑(t+1:Nat)-1) (by omega),ahead h t _ (by omega)]
    exact (show ∀a b c d : Bool,localRule (a ^^ d) b c=(localRule a b c ^^ d)
      by decide) _ _ _ _

theorem right (h : ready y) (o a b : Bool) (i : Int) (l : upper o<i) :
    send o a b y i=y i := untouched h o a b _ (by omega) (by omega)

theorem firstEdge (h : ready y) (o a b : Bool) (t : Nat) :
    ray (send o a b y) t (↑(upper o)+2*↑t)=(ray y t (↑(upper o)+2*↑t) ^^ a) :=
  carry (right h o a b) (by rw [top h,(pins o a b y).1,Bool.xor_comm]) t

theorem secondEdge (h : ready y) (o a b : Bool) (t : Nat) :
    ray (send o a b y) t (↑(upper o)-1+2*↑t)=
      (ray (send o a false y) t (↑(upper o)-1+2*↑t) ^^ b) := by
  apply carry
  · intro i l
    by_cases g : i=upper o
    · subst i
      rw [(pins o a b y).1,(pins o a false y).1]
    rw [right h _ _ _ _ (by omega),right h _ _ _ _ (by omega)]
  rw [(pins o a b y).2,(pins o a false y).2,Bool.false_xor,Bool.xor_comm]

def distance (o : Bool) (j : Int) (t : Nat) := ↑(upper o)+2*↑t=j-1

theorem marker (h : ready y) (g : quiet y j) {o : Bool} {t : Nat} (l : distance o j t)
    (a b : Bool) : ray (send o a b y) t (j-1)=a := by
  have v := firstEdge h o a b t
  unfold distance at l
  rwa [l,g,Bool.false_xor] at v

theorem value (h : ready y) {o : Bool} {t : Nat} (l : distance o j t) (a b : Bool) :
    ray (send o a b y) t (j-2)=(ray (send o a false y) t (j-2) ^^ b) := by
  have v := secondEdge h o a b t
  unfold distance at l
  rwa [show ↑(upper o)-1+2*↑t=j-2 by omega] at v

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
