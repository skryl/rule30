import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowWeight

/-! Every six successive windows force a fresh decision,
with a common old receiver and opposite new values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
open Carrier (ray)

def delay (k d : Nat) := 6*length k d

variable {x y : Row} {h : Int} {s k t : Nat}

theorem losses (p : Source x y h s k) (l : s≤t) (d n : Nat)
    (b : blocked x y (h+↑d) t (t+n*length k d)) :
    count x y (h+↑d) (t+n*length k d)+n ≤ count x y (h+↑d) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc t] at b ⊢
    have r := ih (fun u a g => b u a (by omega))
    have f := fall (x:=x) (y:=y) (i:=h+↑d) (s:=t+n*length k d) (t:=t+n*length k d+length k d)
      (fun u g e => b u (by omega) e) (noisy p (by omega) d)
    omega

theorem frequent (p : Source x y h s k) (l : s≤t) (d : Nat) :
    ∃u : Nat,t≤u ∧ u<t+delay k d ∧ ∃j : Int,h+↑d≤j ∧ j≤h+↑d+4 ∧ fresh x y u j := by
  apply Classical.byContradiction
  intro e
  have b : blocked x y (h+↑d) t (t+6*length k d) :=
    fun u a r j f g q => e ⟨u,a,r,j,f,g,q⟩
  have z := losses p l d 6 b
  have r := bound x y (h+↑d) t
  omega

def recurrent (x y : Row) (j : Int) := ∀k : Nat,∃u : Nat,k≤u ∧ fresh x y u j

theorem fixedSite (p : Source x y h s k) (d : Nat) :
    ∃j : Int,h+↑d≤j ∧ j≤h+↑d+4 ∧ recurrent x y j := by
  let i := h+↑d
  apply Classical.byContradiction
  intro e
  have cutoff (j : Int) (a : i≤j) (b : j≤i+4) :
      ∃r : Nat,∀u : Nat,r≤u → ¬fresh x y u j := by
    apply Classical.byContradiction
    intro z
    apply e
    refine ⟨j,a,b,?_⟩
    intro r
    apply Classical.byContradiction
    intro w
    exact z ⟨r,fun u q g => w ⟨u,q,g⟩⟩
  obtain ⟨r0,b0⟩ := cutoff i (by omega) (by omega)
  obtain ⟨r1,b1⟩ := cutoff (i+1) (by omega) (by omega)
  obtain ⟨r2,b2⟩ := cutoff (i+2) (by omega) (by omega)
  obtain ⟨r3,b3⟩ := cutoff (i+3) (by omega) (by omega)
  obtain ⟨r4,b4⟩ := cutoff (i+4) (by omega) (by omega)
  obtain ⟨u,g,_,j,a,b,f⟩ := frequent p (t:=s+r0+r1+r2+r3+r4) (by omega) d
  have q : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by unfold i;omega
  rcases q with q|q|q|q|q <;> rw [q] at f
  · exact b0 u (by omega) f
  · exact b1 u (by omega) f
  · exact b2 u (by omega) f
  · exact b3 u (by omega) f
  exact b4 u (by omega) f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
