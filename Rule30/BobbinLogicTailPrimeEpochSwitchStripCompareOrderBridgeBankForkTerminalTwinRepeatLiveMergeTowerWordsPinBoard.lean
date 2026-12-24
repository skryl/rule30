import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinGate

/-! Start a phase at the ordinary idle clock boundary with
the passive memory set low. The higher measured ranks can hold
any prescribed finite word. Every one of their guards stays
silent indefinitely on this undisturbed reference. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

def seed := row false false true true

def inputs (w : Word) : Word
  | 0 => false
  | i+1 => w i

def loaded (m : Nat) (w : Word) : Row :=
  Order.shift (load seed half (m+1) span (inputs w)) (-58287)

def slot (n : Nat) := 58287+rank seed half (n+1)

def ready (y : Row) := Agree 58287 y (Live.pins true true y)

def quiet (y : Row) (j : Int) := ∀t : Nat,ray y t (j-1)=false

theorem base : Base seed half := Tower.base false false true true blank

theorem original (m : Nat) (w : Word) :
    ∃k : Nat,loaded m w=board (Live.pins true true blank) (2*k+2) := by
  obtain ⟨k,h⟩ := whenLoaded seed half (m+1) span (inputs w)
  refine ⟨k,?_⟩
  funext i
  rw [loaded,Order.shift,load,h,seed,row,outlet,Tower.original,Merge.sameInitial,
    show (58287:Int)+(-58287+i)=i by omega,board,
    show span+(span+half*k)=span*(2*k+2) by unfold half;rw [Repeat.duration];omega]

theorem floor (m : Nat) (w : Word) : loaded m w 58287=false := by
  have h := Words.current base (m+1) span (inputs w) 0 (by omega)
  rw [loaded,Order.shift,show (-58287:Int)+58287=0 by decide]
  exact h

theorem reference : Agree 58287 (input false false true true) (tape low) := by
  have f : word (Twin.code false false true true) 0 58288=word low 0 58288 := by decide +kernel
  intro i l
  have v := Fork.same f i l
  rw [Fork.physical _ 0,Fork.physical _ 0,evolve,evolve] at v
  exact v

theorem installed (m : Nat) (w : Word) : ready (loaded m w) := by
  obtain ⟨k,h⟩ := original m w
  intro i l
  by_cases r : i≤58272
  · have g := (sourceCycle true true blank 0).times (k+1) i r
    rw [Nat.zero_add,show half*(k+1)=span*(2*k+2) by unfold half;rw [Repeat.duration];omega,
      show ray (Live.pins true true blank) 0=Live.pins true true blank by
        funext j;simp [ray,Rule30.run]] at g
    rw [h,board,g,Live.pins,Live.pins,if_pos r,if_pos r]
  have v := Live.ready true true blank (2*k+1) i (by omega) l
  rw [Live.pins,if_neg r,if_pos l,reference _ l]
  by_cases f : i=58287
  · subst i
    exact (floor m w).trans (targetBit false).symm
  rw [h]
  exact v.trans (samePrefix _ _ (by omega)).symm

theorem far (n : Nat) : 229338<slot n := beyond false false true true blank n

theorem ordered {i j : Nat} (l : i<j) : slot i<slot j :=
  Nat.add_lt_add_left (higher base (Nat.succ_lt_succ l)) _

theorem literal (m : Nat) (w : Word) (n : Nat) (l : n<m) :
    loaded m w (slot n)=w n := by
  rw [loaded,Order.shift,slot,
    show (-58287:Int)+↑(58287+rank seed half (n+1):Nat)=↑(rank seed half (n+1)) by omega]
  exact Words.current base _ _ (inputs w) (n+1) (by omega)

theorem silent (m : Nat) (w : Word) (n : Nat) (l : n<m) :
    quiet (loaded m w) (slot n) := by
  intro t
  have h : age seed half (n+1)≤chosen seed half (m+1) span (inputs w) :=
    Nat.le_trans (mature base (by omega)) (Nat.le_trans (Nat.le_add_right _ span)
      (Words.later _ _ _ _ _))
  rw [loaded,Order.translate,Order.shift,load,←Carrier.add,
    show (-58287:Int)+(↑(slot n)-1)=↑(rank seed half (n+1))-1 by unfold slot;omega]
  exact Tower.silent base _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
