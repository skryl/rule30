import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRelay

/-! A single finite word selects a phase on the same blank
program. Its binary places supply independent perturbations
at the whole sequence of register ranks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
open Carrier (ray Agree)

def deck (w : Nat) := ray base (4*w)

def count (n : Nat) := 4*2^n

def state (n t w : Nat) := Trio.bit (deck w) (site n) t

def pulse (n t w : Nat) := source (deck w) t (site n)

theorem atTime (w t : Nat) : ray (deck w) t=ray base (t+4*w) := by
  rw [deck,←Carrier.add,Nat.add_comm]

theorem small (a b z : Bool) : deck (Wave.phase a b z)=Packed.encode a b z :=
  (Wave.same _ _ _).symm

private theorem limit (t : Nat) (j : Int) (l : 13+2*↑t<j) : ray base t j=false := by
  induction t generalizing j with
  | zero =>
    have a : 0≤j := by omega
    have b : base j=false := by
      rw [base,device,tape,if_neg (by omega)]
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (by decide : program false false false<2^14)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simpa [ray,Rule30.run] using b
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem finite (w : Nat) (j : Int) (l : j<0 ∨ 13+8*↑w<j) : deck w j=false := by
  rcases l with l|l
  · exact (initial.after _).blank _ l
  exact limit (4*w) _ (by omega)

theorem size (n : Nat) : width n=4*count n := by rw [width,count,←Nat.mul_assoc]

theorem double (n : Nat) : count (n+1)=count n+count n := by
  rw [count,count,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem twice (n : Nat) : width (n+1)=width n+width n := by
  rw [size,size,double,Nat.mul_add]

theorem nonzero (n : Nat) : 0<count n := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem earlier (n : Nat) : ready n≤ready (n+1) := by
  unfold ready
  have a := growing n
  have g : width n≤width (n+1) := by rw [twice];omega
  have b := Nat.mul_le_mul (show site n-1≤site (n+1)-1 by omega) g
  omega

theorem active (n t w : Nat) (l : ready n≤t) :
    Active (deck w) t (site n) (width n) := by
  obtain ⟨a,b,c⟩ := (pair n).right (t+4*w) (by omega)
  constructor <;> simp only [atTime,show t+width n+4*w=t+4*w+width n by omega] <;> assumption

theorem write (n t w : Nat) (l : ready n≤t) :
    state n (t+1) w=(state n t w ^^ pulse n t w) := (active n t w l).write

theorem four (n t w : Nat) : state n (t+4) w=state n t (w+1) := by
  rw [state,state,Trio.bit,Trio.bit,atTime,atTime,show t+4+4*w=t+4*(w+1) by omega]

theorem addCount (n t w : Nat) :
    ray (deck (w+count n)) t=ray (deck w) (t+width n) := by
  rw [atTime,atTime,size,show t+4*(w+count n)=t+4*count n+4*w by omega]

theorem flip (n t w : Nat) (l : ready n≤t) :
    state n t (w+count n)=(!state n t w) := by
  rw [state,Trio.bit,addCount]
  exact (active n t w l).flip

theorem lower (n t w : Nat) (l : ready n≤t) :
    Agree (↑(site n)-1) (ray (deck (w+count n)) t) (ray (deck w) t) := by
  rw [addCount]
  exact (active n t w l).lower

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
