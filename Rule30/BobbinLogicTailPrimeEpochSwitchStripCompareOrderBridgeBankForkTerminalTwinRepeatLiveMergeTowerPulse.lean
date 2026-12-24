import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerBeyond

/-! Adjacent registers interact on a single orbit. During a
block in which the lower register complements, the higher one
changes by a bit which itself complements from block to block.
The other, earlier registers return on every block. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)

def command (x : Row) (p t n : Nat) :=
  get x p t (n+1) ^^ get x p (t+width p n) (n+1)

def atBlock (p t n k : Nat) := t+width p n*k

theorem succ (p t n k : Nat) :
    atBlock p t n (k+1)=atBlock p t n k+width p n := by
  rw [atBlock,atBlock,Nat.mul_succ,Nat.add_assoc]

theorem two (p t n k : Nat) :
    atBlock p t n (k+2)=atBlock p t n k+width p (n+1) := by
  rw [succ,succ,double,Nat.add_assoc]

theorem after (p t n k : Nat) : t≤atBlock p t n k := Nat.le_add_right _ _

theorem write (x : Row) (p t n : Nat) :
    get x p (t+width p n) (n+1)=(command x p t n ^^ get x p t (n+1)) :=
  (show ∀u v : Bool,v=((u ^^ v) ^^ u) by decide) _ _

variable {x : Row} {p n t : Nat}

theorem opposite (h : Base x p) (a : age x p (n+1)≤t) :
    command x p (t+width p n) n=(!command x p t n) := by
  rw [command,command,Nat.add_assoc,←double,doubled h _ a]
  exact (show ∀a b : Bool,(b ^^ !a)=(!(a ^^ b)) by decide) _ _

theorem responds (h : Base x p) (a : age x p (n+1)≤t) (k : Nat) :
    command x p (atBlock p t n k) n=
      (command x p t n ^^ (get x p t n ^^ get x p (atBlock p t n k) n)) := by
  have b := Nat.le_trans (mature h (Nat.le_succ n)) a
  induction k with
  | zero => simp [atBlock]
  | succ k ih =>
    rw [succ,opposite h (Nat.le_trans a (after _ _ _ _)),
      doubled h _ (Nat.le_trans b (after _ _ _ _)),ih]
    exact (show ∀a b c : Bool,(!(a ^^ (b ^^ c)))=(a ^^ (b ^^ !c)) by decide) _ _ _

theorem common (h : Base x p) (a : age x p n≤t) (k : Nat) :
    Agree (↑(rank x p n)-1) (ray x (atBlock p t n k)) (ray x t) :=
  (still h n a).times k

theorem both (h : Base x p) (a : age x p (n+1)≤t) (d e : Bool) :
    ∃k : Nat,k<4 ∧ get x p (atBlock p t n k) n=d ∧
      get x p (atBlock p t n k) (n+1)=e := by
  have b := Nat.le_trans (mature h (Nat.le_succ n)) a
  obtain ⟨k,u,g⟩ : ∃k : Nat,k<2 ∧ get x p (atBlock p t n k) n=d := by
    by_cases v : get x p t n=d
    · exact ⟨0,by decide,by simpa [atBlock] using v⟩
    refine ⟨1,by decide,?_⟩
    rw [atBlock,Nat.mul_one,doubled h _ b]
    exact (show ∀d e : Bool,d≠e → (!d)=e by decide) _ _ v
  by_cases v : get x p (atBlock p t n k) (n+1)=e
  · exact ⟨k,by omega,g,v⟩
  have z := Nat.le_trans a (after p t n k)
  refine ⟨k+2,by omega,?_,?_⟩
  · rw [two,earlier h (Nat.lt_succ_self _) z,g]
  rw [two,doubled h _ z]
  exact (show ∀d e : Bool,d≠e → (!d)=e by decide) _ _ v

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
