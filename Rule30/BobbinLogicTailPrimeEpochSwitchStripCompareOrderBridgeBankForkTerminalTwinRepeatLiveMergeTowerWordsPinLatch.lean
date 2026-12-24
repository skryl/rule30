import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinSchedule

/-! The first cell above a mature register is high. No
extra initial marker is needed. The permanently low guard
causes a high reading to set that neighbour irreversibly. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)

variable {x : Row} {j : Int} {s t p n : Nat}

theorem propagate (g : ray x t (j-1)=false) :
    ray x (t+1) (j+1)=(ray x t j || ray x t (j+1)) := by
  rw [Carrier.advance,show j+1-2=j-1 by omega,show j+1-1=j by omega,
    g,localRule,Bool.false_xor]

theorem captured (r : s<t) (v : ray x s j=true)
    (h : ∀u : Nat,s≤u → u<t → ray x u (j-1)=false) :
    ray x t (j+1)=true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [propagate (h t (by omega) (by omega))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with f|f
    · subst t
      rw [v,Bool.true_or]
    rw [ih f (fun u l b => h u l (by omega)),Bool.or_true]

theorem enough (h : Base x p) (r : 0<n) :
    age x p n+width p n<age x p (n+1) := by
  have a := higher h r
  rw [rank] at a
  have b : rank x p n<rank x p (n+1) := higher h (Nat.lt_succ_self n)
  have w : 0<width p n := Nat.mul_pos h.pos (Nat.pow_pos (by decide))
  have f : (rank x p n-1)*width p n+width p n=rank x p n*width p n := by
    rw [←Nat.succ_mul,show (rank x p n-1).succ=rank x p n by omega]
  rw [age,age,f,double,Nat.mul_add]
  have e := Nat.mul_le_mul_right (width p n)
    (show rank x p n≤rank x p (n+1)-1 by omega)
  have z := Nat.mul_pos a w
  omega

theorem matureLatch (h : Base x p) (r : 0<n) (l : age x p (n+1)≤t) :
    ray x t (↑(rank x p n)+1)=true := by
  have g := enough h r
  have v : ∃s : Nat,age x p n≤s ∧ s<t ∧ get x p s n=true := by
    cases f : get x p (age x p n) n with
    | true => exact ⟨_,Nat.le_refl _,by omega,f⟩
    | false =>
      refine ⟨age x p n+width p n,by omega,by omega,?_⟩
      rw [doubled h _ (Nat.le_refl _),f];rfl
  obtain ⟨s,a,b,c⟩ := v
  exact captured b c (fun _ e _ => Tower.silent h _ (Nat.le_trans a e))

theorem high (m n : Nat) (w : Word) (r : n<m) :
    loaded m w (↑(slot n)+1)=true := by
  have g : age seed half (n+1+1)≤chosen seed half (m+1) span (inputs w) :=
    Nat.le_trans (mature base (by omega))
      (Nat.le_trans (Nat.le_add_right _ span) (Words.later _ _ _ _ _))
  rw [loaded,Order.shift,load,show (-58287:Int)+(↑(slot n)+1)=
    ↑(rank seed half (n+1))+1 by unfold slot;omega]
  exact matureLatch base (by omega) g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
