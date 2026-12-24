import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanWave

/-! The continuation is forced. A high on the predecessor
erases any initial value on the next ray, and this happens
in at most 32 ticks per step east. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)
open Clock (Returns)

def cell (t j : Nat) := ray base t (87866+↑j)

theorem step (t j : Nat) : cell (t+1) (j+2)=localRule (cell t j) (cell t (j+1)) (cell t (j+2)) := by
  unfold cell
  rw [Carrier.advance,show (87866:Int)+↑(j+2)-2=87866+↑j by omega,
    show (87866:Int)+↑(j+2)-1=87866+↑(j+1) by omega]

private theorem extend {t j : Nat} (l : j+2≤size)
    (a : ∀u : Nat,t≤u → cell u j=state u j)
    (b : ∀u : Nat,t≤u → cell u (j+1)=state u (j+1))
    (u : Nat) (c : t+32≤u) : cell u (j+2)=state u (j+2) := by
  obtain ⟨r,d,z⟩ := reset j (by omega)
  let v := t+((32+r-t%32)%32)
  have y : v%32=r := by unfold v;omega
  have h : state v (j+1)=true := by rw [state,y];exact z
  have p : t≤v := by unfold v;omega
  have e : v+1≤u := by unfold v;omega
  clear c
  induction e with
  | refl =>
    rw [step,law _ _ l,a _ p,b _ p,h,localRule,localRule,Bool.true_or,Bool.true_or]
  | step e ih =>
    have g := Nat.le_trans (Nat.le_trans p (Nat.le_succ v)) e
    rw [step,law _ _ l,a _ g,b _ g,ih]

theorem physical (j : Nat) (l : j≤size) (t : Nat) (c : 176768+32*j≤t) :
    cell t j=state t j := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    match j with
    | 0 =>
      have y := (low ⟨t%32,by omega⟩).1
      rw [cell,show (87866:Int)+↑(0:Nat)=87866 by decide,(waveform _ (by omega)).1]
      exact y.symm
    | 1 =>
      have y := (low ⟨t%32,by omega⟩).2
      rw [cell,show (87866:Int)+↑(1:Nat)=87867 by decide,(waveform _ (by omega)).2]
      exact y.symm
    | j+2 =>
      apply extend (t:=176768+32*(j+1)) l _ _ _ (by omega)
      · exact fun u a => ih j (by omega) (by omega) u (by omega)
      exact fun u a => ih (j+1) (by omega) (by omega) u a

def settled := 176768+32*size

theorem whole : Returns base (87866+↑size) settled 32 := by
  intro j h
  by_cases e : j<87866
  · exact Packed.fullCycle.later (by unfold settled;omega) _ (by omega)
  let i := (j-87866).toNat
  have v : j=87866+↑i := by unfold i;omega
  have a : i≤size := by unfold i;omega
  rw [v]
  change cell (settled+32) i=cell settled i
  rw [physical i a _ (by unfold settled;omega),physical i a _ (by unfold settled;omega),
    state,state,show (settled+32)%32=settled%32 by omega]

theorem laterRank (n : Nat) : 87866+size<site (n+1) := by
  have g := whole.times (2^n)
  have m : width (n+1)=32*2^n := by
    rw [width,Nat.pow_succ,Nat.mul_comm (2^n),←Nat.mul_assoc]
  rw [←m] at g
  have y := (target _).outside g
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
