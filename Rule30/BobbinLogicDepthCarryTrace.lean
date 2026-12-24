import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeBranch

/-! The next two moving cells retain their initial data up to triangular masks that are common to every visit at this depth and independent of all further western cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

/-- The record's cell at the beginning of any odd epoch has this future. -/
def sample (a b : Bool) (p : Nat) := epoch (program a b) p 1

def input (a b : Bool) (p d t : Nat) := cell (sample a b p) t d

/-- The payload's XOR offset and the offset for the cell after it. -/
def mask (a b : Bool) (p d : Nat) : Nat → Bool
  | 0 => false
  | t+1 => mask a b p d t ^^
      (input a b p d t || input a b p (d-1) t)

def codeAt (a b : Bool) (p d : Nat) (u : Bool) : Nat → Bool
  | 0 => false
  | t+1 => codeAt a b p d u t ^^
      ((u ^^ mask a b p d t) || input a b p d t)

variable {a b : Bool} {p d : Nat} {z : Row}

theorem head (r : Record (program a b) p d) (h : Admits a b d z)
    (n t m : Nat) (l : m≤d) :
    cell (epoch z p (2*n+1)) t m=input a b p m t := by
  have e : Match (epoch (program a b) p (2*n+1)) (sample a b p) (atDepth d-1) := by
    intro i k
    by_cases v : atDepth d<i
    · exact (matchEpoch r _ i v).trans (matchEpoch r _ i v).symm
    rw [show i=atDepth d by omega,Depth.odd r n,sample,show (1:Nat)=2*0+1 by decide,Depth.odd r 0]
  rw [Range.prefixAt h _ _ _ _ l]
  exact carried e t _ (by unfold atDepth;omega)

theorem cleared (r : Record (program a b) p d) :
    input a b p d p=false := by
  have h := Depth.even r 1 (atDepth d) (by omega)
  rw [input,sample,cell,epoch,Nat.mul_one,Bridge.add]
  rw [epoch,show p*(2*1)=p+p by omega,Depth.west a b _ (by have := r.pos;unfold atDepth;omega)] at h
  exact h

def recordBit (z : Row) (d : Nat) := z (atDepth (d+1))
def targetBit (z : Row) (d : Nat) := z (atDepth (d+2))

theorem transit (r : Record (program a b) p d) (h : Admits a b d z) (n t : Nat) :
    let x := epoch z p (2*n+1)
    cell x t (d+1)=(recordBit x d ^^ mask a b p d t) ∧
    cell x t (d+2)=(targetBit x d ^^ codeAt a b p d (recordBit x d) t) := by
  induction t with
  | zero => simp [cell,Bridge.zero,mask,codeAt,recordBit,targetBit]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [Range.left _ _ _ r.pos,localStep,ih.1,ih.2,head r h n t d (by omega),
      head r h n t (d-1) (by omega),mask,codeAt,Bool.xor_assoc,Bool.xor_assoc]
    exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
