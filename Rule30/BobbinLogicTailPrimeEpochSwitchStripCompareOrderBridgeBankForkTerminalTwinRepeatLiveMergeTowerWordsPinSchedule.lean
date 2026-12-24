import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinBroadcast

/-! Some fixed input pair reaches arbitrarily many registers.
The existence of this pair is a two-colour pigeonhole argument.
For any finite set of target indices there is no need to decide
which colour is infinite. The matching addresses are computable. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)

theorem unbounded : ∃o : Bool,∀k : Nat,∃n : Nat,k≤n ∧ lane n=o := by
  by_cases b : ∀k : Nat,∃n : Nat,k≤n ∧ lane n=false
  · exact ⟨false,b⟩
  refine ⟨true,?_⟩
  intro k
  apply Classical.byContradiction
  intro h
  apply b
  intro j
  refine ⟨k+j,by omega,?_⟩
  cases f : lane (k+j)
  · rfl
  exact False.elim (h ⟨k+j,by omega,f⟩)

theorem schedule :
    ∃o : Bool,∃f : Nat → Nat,(∀i : Nat,lane (f i)=o) ∧
      (∀i j : Nat,i<j → f i<f j) ∧ (∀i j : Nat,i<j → time (f i)<time (f j)) := by
  obtain ⟨o,h⟩ := unbounded
  let pick := fun k => Classical.choose (h k)
  have g (k : Nat) : k≤pick k ∧ lane (pick k)=o := Classical.choose_spec (h k)
  let f := Nat.rec (motive:=fun _ => Nat) (pick 0) (fun _ j => pick (j+1))
  have step (i : Nat) : f (i+1)=pick (f i+1) := rfl
  have asc (i j : Nat) (l : i<j) : f i<f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have b : f j<f (j+1) := (g (f j+1)).1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|r
      · subst i;exact b
      exact Nat.lt_trans (ih r) b
  refine ⟨o,f,?_,asc,fun i j l => earlier (asc i j l)⟩
  intro i
  cases i with
  | zero => exact (g 0).2
  | succ i => exact (g (f i+1)).2

theorem west :
    ∃u v : Nat,0<v ∧ u+v≤2^(2*(span*2)) ∧
      ∀o a b : Bool,∀y : Row,∀j : Int,j≤58272-↑u →
        send o a b y (j-↑v)=send o a b y j := by
  obtain ⟨u,v,h,s,g⟩ := Live.fixed
  refine ⟨u,v,h,s,?_⟩
  intro o a b y j l
  rw [source _ _ _ _ _ (by omega),source _ _ _ _ _ (by omega),g _ _ _ _ l]

def limit (m : Nat) (w : Word) :=
  58287+2*(span+chosen seed half (m+1) span (inputs w))

theorem blankTail (m : Nat) (w : Word) (j : Int) (h : ↑(limit m w)<j) :
    loaded m w j=false := by
  unfold limit seed at h
  exact Words.east false false true true (m+1) span (inputs w) (-58287+j) (by omega)

theorem boundary (m : Nat) (w : Word) (o a b : Bool) (j : Int) (h : ↑(limit m w)<j) :
    broadcast m w o a b j=false := by
  have s := h
  unfold limit at s
  have f := bounds o
  rw [broadcast,right (installed _ _) _ _ _ _ (by omega),blankTail _ _ _ h]

theorem exterior (m n : Nat) (w : Word) (a b v : Bool) (j : Int)
    (h : ↑(limit m w)<j) (r : ↑(slot n)<j) : config m w n a b v j=false := by
  have s := h
  unfold limit at s
  have f := bounds (lane n)
  rw [only _ _ _ _ _ _ _ (by omega) (by omega) (by omega),blankTail _ _ _ h]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
