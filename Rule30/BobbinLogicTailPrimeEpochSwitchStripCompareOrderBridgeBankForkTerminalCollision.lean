import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalExtension

/-! On the leading characteristic of a three-cell packet,
the first cell always differs from its reference by the
original data bit. The other two have exact triangular XOR
updates. The initial rows only need a common finite interval
immediately east of the packet. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Carrier (ray Agree)

def front (t : Nat) := 482607+2*t

def load (x : Row) (a b c d : Bool) :=
  ∀j : Int,482605≤j → j≤603583 → x j=input a b c d j

def background (c d : Bool) := input false false c d

def channel (x : Row) (t : Nat) (k : Int) := ray x t (↑(front t)+k)

variable {a b c d : Bool} {x : Row}

theorem common (g : load x a b c d) (j : Int) (h : 482607<j) (l : j≤603583) :
    x j=background c d j := by
  rw [g _ (by omega) l,background]
  by_cases e : j=603581
  · subst j;exact (literal _ _ _ _).2.2.1.trans (literal _ _ _ _).2.2.1.symm
  by_cases y : j=603578
  · subst j;exact (literal _ _ _ _).2.2.2.trans (literal _ _ _ _).2.2.2.symm
  exact (fixed _ _ _ _ _ (by omega) (by omega) e y).trans
    (fixed _ _ _ _ _ (by omega) (by omega) e y).symm

theorem shadow (g : load x a b c d) (t : Nat) (j : Int)
    (h : ↑(front t)<j) (l : j≤603583) :
    ray x t j=ray (background c d) t j := by
  induction t generalizing j with
  | zero =>
    have e := common g j (by unfold front at h;omega) l
    simpa [ray,Rule30.run] using e
  | succ t ih =>
    have f : (↑(front t):Int)+2<j := by unfold front at *;omega
    rw [Carrier.advance,Carrier.advance,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem emit (x : Row) (t : Nat) (k : Int) :
    channel x (t+1) k=(channel x t k ^^ (channel x t (k+1) || channel x t (k+2))) := by
  unfold channel
  rw [Carrier.advance,show (↑(front (t+1)):Int)+k-2=↑(front t)+k by unfold front;omega,
    show (↑(front (t+1)):Int)+k-1=↑(front t)+(k+1) by unfold front;omega,
    show (↑(front (t+1)):Int)+k=↑(front t)+(k+2) by unfold front;omega,localRule]

theorem leading (g : load x a b c d) (t : Nat) (l : t≤60488) :
    channel x t 0=(a ^^ channel (background c d) t 0) := by
  induction t with
  | zero =>
    have f : x 482607=a := (g _ (by decide) (by decide)).trans (literal _ _ _ _).1
    have n : background c d 482607=false := (literal false false c d).1
    simp [channel,ray,Rule30.run,front,f,n]
  | succ t ih =>
    have e (k : Int) (a : 0<k) (b : k≤2) :
        channel x t k=channel (background c d) t k :=
      shadow g t _ (by omega) (by unfold front;omega)
    rw [emit,emit _ t 0,ih (by omega),e _ (by decide) (by decide),
      e _ (by decide) (by decide),Bool.xor_assoc]

theorem start (g : load x a b c d) : channel x 0 (-1)=b ∧ channel x 0 (-2)=true := by
  have f : x 482606=b := (g _ (by decide) (by decide)).trans (literal _ _ _ _).2.1
  have n : x 482605=true := by
    rw [g _ (by decide) (by decide),fixed _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    decide +kernel
  exact ⟨f,n⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
