import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioMark

/-! Select successive nonlinear visits at higher and higher registers.
Leave at least one tick per intervening ray after each selected
write. All dates describe observations of the unmodified orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

def pick (x : Row) (t m s : Nat) :=
  search x (dest x t (m+2)) (span m) (max s (fromTime x t (m+2))) (cycle (span m))

def gap (x : Row) (t m : Nat) := dest x t (m+3)-dest x t (m+2)+1

def launch (x : Row) (t s : Nat) : Nat → Nat
  | 0 => pick x t 0 s
  | m+1 => pick x t (m+1) (launch x t s m+gap x t m)

structure Strike (x : Row) (t m u : Nat) : Prop where
  ready : fromTime x t (m+2)≤u
  chosen : Mark x (dest x t (m+2)) (span m) u
  gates : ∃a b sign : Bool,
    Block x u (dest x t m) (dest x t (m+1)) (dest x t (m+2)) (span m) a b sign
  toggled : bit x (dest x t (m+2)) (u+1)=(!bit x (dest x t (m+2)) u)

variable {x : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}

theorem selected (h : installed x t n w q) (m s : Nat) :
    let v := pick x t m s
    s≤v ∧ v<max s (fromTime x t (m+2))+cycle (span m) ∧ Strike x t m v := by
  have a := readyAt h m
  obtain ⟨lo,hi,z⟩ := finds (existsMark a (Nat.le_max_right s _))
  have g := Nat.le_trans (Nat.le_max_right _ _) lo
  refine ⟨Nat.le_trans (Nat.le_max_left _ _) lo,hi,g,z,identified a g z.1,?_⟩
  dsimp only [pick]
  rw [operation a g,z.2.1,Bool.xor_true]

theorem launched (h : installed x t n w q) (s m : Nat) :
    Strike x t m (launch x t s m) := by
  cases m with
  | zero => exact (selected h 0 s).2.2
  | succ m => exact (selected h (m+1) (launch x t s m+gap x t m)).2.2

theorem separated (h : installed x t n w q) (s m : Nat) :
    launch x t s m+1+(dest x t (m+3)-dest x t (m+2))≤launch x t s (m+1) := by
  rw [show launch x t s m+1+(dest x t (m+3)-dest x t (m+2))=
    launch x t s m+gap x t m by unfold gap;omega]
  exact (selected h (m+1) (launch x t s m+gap x t m)).1

theorem unbounded (h : installed x t n w q) (s m : Nat) :
    s+m≤launch x t s m ∧ m+2≤dest x t (m+2) := by
  have bound (j : Nat) : j≤dest x t j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.le_trans (Nat.succ_le_succ ih) (deeper h j)
  refine ⟨?_,bound _⟩
  induction m with
  | zero => exact (selected h 0 s).1
  | succ m ih =>
    have a := separated h s m
    omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
