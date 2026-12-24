import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWords

/-! A sample of n consecutive ranks determines the phase
modulo 2^n blocks, after the registers have settled. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word)

variable {x : Row} {p n s t : Nat}

theorem count (h : Base x p) (g : age x p n≤s)
    (l : ∃k : Nat,t=s+p*k) (v : ∀i : Nat,i<n → get x p s i=get x p t i) :
    ∃k : Nat,t=s+width p n*k := by
  induction n with
  | zero => simpa only [width,Nat.pow_zero,Nat.mul_one] using l
  | succ n ih =>
    have a := Nat.le_trans (mature h (Nat.le_succ n)) g
    obtain ⟨k,z⟩ := ih a (fun i e => v i (by omega))
    obtain ⟨m,u⟩ : ∃m : Nat,k=m+m ∨ k=m+m+1 := ⟨k/2,by omega⟩
    rcases u with u|u
    · exact ⟨m,by rw [z,u,double,Nat.mul_add,Nat.add_mul]⟩
    have d := v n (Nat.lt_succ_self _)
    rw [z,u,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.add_mul,←Nat.add_assoc,
      show s+(width p n+width p n)*m+width p n=s+width p n+(width p n+width p n)*m
        by omega,←double] at d
    have e : get x p (s+width p n+width p (n+1)*m) n=get x p (s+width p n) n :=
      (cycle h n (Nat.le_trans a (Nat.le_add_right _ _))).times m _ (Int.le_refl _)
    have f := d.trans (e.trans (doubled h n a))
    exact False.elim ((show ∀b : Bool,b≠(!b) by decide) _ f)

theorem stay (h : Base x p) (g : age x p n≤s)
    (l : ∃k : Nat,t=s+p*k) (v : ∀i : Nat,i<n → get x p s i=get x p t i) :
    Agree (↑(rank x p n)-1) (ray x s) (ray x t) := by
  obtain ⟨k,z⟩ := count h g l v
  rw [z]
  exact fun i e => ((still h n g).times k i e).symm

theorem period (h : Base x p) (g : age x p n≤s) {i j : Nat}
    (v : ∀r : Nat,r<n → get x p (s+p*i) r=get x p (s+p*j) r) :
    Agree (↑(rank x p n)-1) (ray x (s+p*i)) (ray x (s+p*j)) := by
  rcases Nat.le_total i j with l|l
  · refine stay h (Nat.le_trans g (Nat.le_add_right _ _)) ⟨j-i,?_⟩ v
    rw [Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le l]
  have z := stay h (Nat.le_trans g (Nat.le_add_right s (p*j))) (t:=s+p*i)
    ⟨i-j,by rw [Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le l]⟩
    (fun r e => (v r e).symm)
  exact fun r e => (z r e).symm

theorem once (h : Base x p) (g : age x p n≤s) (w : Word) {t : Nat}
    (a : s≤t) (b : t<s+width p n) (c : ∃k : Nat,t=s+p*k)
    (r : ∀i : Nat,i<n → get x p t i=w i) : t=mark x p s w n := by
  have f := assigned h g w
  have z := bound x p s w n h.pos
  have y := later x p s w n
  obtain ⟨u,d⟩ := c
  obtain ⟨v,e⟩ := offset x p s w n
  rcases Nat.le_total u v with l|l
  · have m : ∃k : Nat,mark x p s w n=t+p*k := by
      refine ⟨v-u,?_⟩
      rw [d,e,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le l]
    obtain ⟨k,kp⟩ := count h (Nat.le_trans g a) m (fun i l => (r i l).trans (f i l).symm)
    cases k with
    | zero => rw [kp,Nat.mul_zero,Nat.add_zero]
    | succ k => rw [Nat.mul_succ] at kp;omega
  have m : ∃k : Nat,t=mark x p s w n+p*k := by
    refine ⟨u-v,?_⟩
    rw [d,e,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le l]
  obtain ⟨k,kp⟩ := count h (Nat.le_trans g y) m (fun i l => (f i l).trans (r i l).symm)
  cases k with
  | zero => rw [kp,Nat.mul_zero,Nat.add_zero]
  | succ k => rw [Nat.mul_succ] at kp;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
