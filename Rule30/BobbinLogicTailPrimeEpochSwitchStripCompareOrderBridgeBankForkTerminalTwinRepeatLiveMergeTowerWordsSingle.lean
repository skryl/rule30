import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsSense

/-! Use the control bit at a single ordinary Rule 30 step.
For unboundedly many ranks one common phase of the switching
clock attains the full truth-table degree. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word parity)

def full (x : Row) (p n u : Nat) :=
  parity n (action x p (age x p n+u) n 1)=true

def direct (x : Row) (p m n j : Nat) (z : Word) (s t : Nat) :=
  Trial x p m n j 1 z s t ∧
  ray x s (↑(rank x p n)-1)=false ∧ ray x t (↑(rank x p n)-1)=false ∧
  ray x s (↑(rank x p n)-2)≠ray x t (↑(rank x p n)-2)

variable {x : Row} {p s n m j u : Nat}

theorem single (h : Base x p) (g : age x p m≤s) (l : j<n) (r : n<m)
    (v : parity n (action x p s n 1)=true) (z : Word) :
    ∃i k : Nat,s+p*i<s+width p m ∧ s+p*k<s+width p m ∧
      direct x p m n j z (s+p*i) (s+p*k) := by
  obtain ⟨i,k,a,b,w⟩ := compare h g l r v z
  have f := Nat.le_trans (mature h (Nat.le_of_lt r)) g
  have e := w.same n r (by omega)
  refine ⟨i,k,a,b,w,silent h _ (by omega),silent h _ (by omega),?_⟩
  intro d
  apply w.result
  rw [physical h n (by omega),physical h n (by omega),d,e]

private theorem recurrent (r : Nat → Nat → Prop) (p b : Nat)
    (g : ∀n : Nat,b≤n → ∃i : Nat,i<p ∧ r n i) :
    ∃i : Nat,i<p ∧ ∀k : Nat,∃n : Nat,k≤n ∧ r n i := by
  induction p generalizing b with
  | zero =>
    obtain ⟨i,l,_⟩ := g b (Nat.le_refl _)
    omega
  | succ p ih =>
    by_cases a : ∀k : Nat,∃n : Nat,k≤n ∧ r n p
    · exact ⟨p,by omega,a⟩
    obtain ⟨t,z⟩ : ∃t : Nat,∀n : Nat,t≤n → ¬r n p := by
      apply Classical.byContradiction
      intro f
      apply a
      intro k
      apply Classical.byContradiction
      intro e
      exact f ⟨k,fun n l q => e ⟨n,l,q⟩⟩
    have lower (n : Nat) (l : b+t≤n) : ∃i : Nat,i<p ∧ r n i := by
      obtain ⟨i,u,v⟩ := g n (by omega)
      have m : i≠p := fun e => z n (by omega) (e ▸ v)
      exact ⟨i,by omega,v⟩
    obtain ⟨i,l,e⟩ := ih _ lower
    exact ⟨i,by omega,e⟩

theorem everyRank (h : Base x p) (n : Nat) : ∃u : Nat,u<p ∧ full x p n u :=
  step h (Nat.le_refl (age x p n))

theorem common (h : Base x p) :
    ∃u : Nat,u<p ∧ ∀k : Nat,∃n : Nat,k≤n ∧ full x p n u :=
  recurrent (full x p) p 0 (fun n _ => everyRank h n)

theorem aligned (h : Base x p) (v : full x p n u) (k : Nat) :
    parity n (action x p (age x p n+u+p*k) n 1)=true := by
  rw [uniform h (Nat.le_add_right (age x p n) u) 1 k]
  exact v

theorem remote (h : Base x p) (v : full x p n u) (l : j<n) (r : n<m)
    (z : Word) (b : Nat) :
    ∃i k : Nat,b<i ∧ b<k ∧ direct x p m n j z (u+p*i) (u+p*k) := by
  let t := b+age x p m+1
  have a : t≤p*t := by simpa using Nat.mul_le_mul_right t h.pos
  have g : age x p m≤age x p n+u+p*t := by unfold t at *;omega
  obtain ⟨i,k,_,_,w⟩ := single h g l r (aligned h v t) z
  let d := (rank x p n-1)*2^n
  have e : age x p n=p*d := by
    rw [age,width,show d=(rank x p n-1)*2^n by rfl,←Nat.mul_assoc,←Nat.mul_assoc,
      Nat.mul_comm (rank x p n-1)]
  have f (i : Nat) : age x p n+u+p*t+p*i=u+p*(d+t+i) := by
    rw [e,Nat.mul_add p (d+t) i,Nat.mul_add p d t];omega
  rw [f i,f k] at w
  exact ⟨_,_,by unfold t;omega,by unfold t;omega,w⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
