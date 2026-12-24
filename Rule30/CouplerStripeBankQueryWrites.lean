import Rule30.CouplerStripeBankQuerySelect
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFrequent

/-! A difference in stored answers forces recurrent physical decisions everywhere to the east. The guarantee is for each band of five consecutive rays. -/
namespace Rule30.WriteChain.Bank.Query
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin

variable {x y : Row} {t n : Nat} {w : Nat → Bool} {a h b u v r : Bool}

theorem broadcast (c : At x t n w a h b) (d : At y t n w u v r)
    (e : value t n w a h b≠value t n w u v r) :
    Flow.Source x y (tap n) (t+2) (2*2^n) := by
  constructor
  · intro s l
    obtain ⟨k,rfl⟩ : ∃k,s=t+k := ⟨s-t,by omega⟩
    have f := difference c d k (by omega)
    intro h
    rw [h,Bool.xor_self] at f
    exact e ((show ∀q p : Bool,false=(q ^^ p) → q=p by decide) _ _ f)
  intro s l
  obtain ⟨k,rfl⟩ : ∃k,s=t+k := ⟨s-t,by omega⟩
  obtain ⟨z,i⟩ := Shield.possible t n w (value t n w a h b)
  rw [show 2*(2*2^n)=span n by unfold span;omega,Nat.add_assoc,Carrier.add x t (k+span n),Carrier.add x t k,
    track (bind c i) (by omega : 2≤k+span n),track (bind c i) (by omega : 2≤k)]
  exact complement i k

theorem reach (c : At x t n w a h b) (d : At y t n w u v r)
    (e : value t n w a h b≠value t n w u v r) (D s : Nat) (l : t+2≤s) :
    ∃z : Nat,s≤z ∧ z<s+6*(D+span n+6) ∧ ∃i : Int,
      ↑(tap n)+↑D≤i ∧ i≤↑(tap n)+↑D+4 ∧
      ray x z i=ray y z i ∧ ray x (z+1) i≠ray y (z+1) i := by
  obtain ⟨z,f,g,i,k,m,o⟩ := Flow.frequent (broadcast c d e) l D
  unfold Flow.delay Flow.length at g
  exact ⟨z,f,by unfold span;omega,i,k,m,o⟩

theorem literalWrite (n : Nat) (w : Nat → Bool) (a : Bool) (D : Nat)
    (e : a=Degree.delta 0 n 0 1 w) :
    let x := lit n w a false false
    let y := lit n w a false true
    (∀i : Int,i≠tap n → x i=y i) ∧
    ∃i : Int,↑(tap n)+↑D≤i ∧ i≤↑(tap n)+↑D+4 ∧ Flow.recurrent x y i := by
  refine ⟨fun i l => by simp [lit,l],?_⟩
  apply Flow.fixedSite _ D (s:=0+2) (k:=2*2^n)
  apply broadcast (literal _ _ _ _ _) (literal _ _ _ _ _)
  simp [value,answer,e]

end Rule30.WriteChain.Bank.Query
