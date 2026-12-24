import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankFork

/-! Eventual agreement with a reference orbit. At every intervening
column a recurring high cell overwrites the next column. Thus a
finite gate can select an entire later interval, independently of
all initial cells beyond the gate. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)
open Clock (Returns Tap)

def Joined (x y : Row) (j : Nat) := ∃s : Nat,Agree j (ray x s) (ray y s)

variable {x y : Row} {i j p s t : Nat}

theorem remain (a : Agree ↑i (ray x s) (ray y s)) (l : s≤t) :
    Agree ↑i (ray x t) (ray y t) := by
  have h := a.after (t-s)
  rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l] at h

theorem reset (a : Agree ↑i (ray x t) (ray y t)) (e : ray y t i=true) :
    Agree ↑(i+1) (ray x (t+1)) (ray y (t+1)) := by
  intro k b
  by_cases g : k=↑(i+1)
  · subst k
    rw [Carrier.advance,Carrier.advance,a _ (by omega),a _ (by omega),
      show (↑(i+1):Int)-1=↑i by omega,e,localRule,localRule,Bool.true_or,Bool.true_or]
  exact remain a (Nat.le_succ _) _ (by omega)

theorem propagate (h : Joined x y i) (p0 : 0<p) (a : Returns y ↑i 0 p)
    (g : ∃t : Nat,ray y t i=true) : Joined x y (i+1) := by
  obtain ⟨s,l⟩ := h
  obtain ⟨u,e⟩ := g
  have n : s≤u+p*s := by
    have b := Nat.mul_le_mul_right s p0
    omega
  have eq := ((a.later (Nat.zero_le u)).times s) i (Int.le_refl _)
  exact ⟨_,reset (remain l n) (eq.trans e)⟩

theorem fill (h : Joined x y i) (l : i≤j) (p0 : 0<p) (a : Returns y ↑j 0 p)
    (g : ∀k : Nat,i≤k → k<j → ∃t : Nat,ray y t k=true) : Joined x y j := by
  induction l with
  | refl => exact h
  | step l ih =>
    rename_i k
    have b : Returns y ↑k 0 p := a.narrow (by omega)
    exact propagate (ih b (fun r v q => g r v (by omega))) p0 b (g k l (by omega))

theorem sameTap (a : Tap x p i) (b : Tap y p j) (p0 : 0<p)
    (h : Joined x y (j-1)) : i=j := by
  obtain ⟨s,q⟩ := h
  let t := s+(j-1)*p
  have u : (j-1)*p≤t := by unfold t;omega
  have v : s≤t := by unfold t;omega
  have eq (n : Nat) (e : t≤n) : Agree (↑j-1) (ray x n) (ray y n) := by
    have p := b.pos
    exact fun r l => remain q (Nat.le_trans v e) r (by omega)
  have rep : Returns x (↑j-1) t p :=
    fun r l => (eq _ (Nat.le_add_right t p) r l).trans
      ((b.prior.later u r l).trans (eq _ (Nat.le_refl t) r l).symm)
  have d (n : Nat) (e : t≤n) :
      (ray x n j ^^ ray y n j)=(ray x t j ^^ ray y t j) := by
    induction e with
    | refl => rfl
    | step l ih =>
      rename_i n
      rw [Carrier.advance,Carrier.advance,eq _ l _ (by omega),eq _ l _ (by omega),
        b.guard (Nat.le_trans u l),localRule,localRule,Bool.false_or,Bool.false_or]
      exact (show ∀a b c d : Bool,(b ^^ c)=d → (a ^^ b ^^ (a ^^ c))=d by decide) _ _ _ _ ih
  apply a.found p0 rep
  have f := d (t+p+p) (by omega)
  rw [b.flip _ (by omega)] at f
  exact (show ∀a b c d : Bool,(a ^^ (!c))=d → (b ^^ c)=d → a≠b by decide)
    _ _ _ _ f (d _ (Nat.le_add_right t p))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
