import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinTransfer

/-! A finite phase window also suffices. The induction uses
only a pair of boundary cells. It works with any initial
cells ahead of the window and arbitrary other western data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray)

def On (x y : Row) (a b : Nat) (i : Int) :=
  ∀t : Nat,a≤t → t≤b → ray x t i=ray y t i

def Window (x y : Row) (i b : Nat) :=
  On x y 0 b (↑i-1) ∧ On x y 0 b i

variable {x y : Row} {a b i j k : Nat}

private theorem once (p : On x y a b (↑k-1)) (q : On x y a b k)
    (u : Nat) (l : a≤u) (h : u<a+16) (e : ray y u k=true) :
    On x y (a+16) b (↑k+1) := by
  have g (t : Nat) (s : u+1≤t) (n : t≤b) : ray x t (↑k+1)=ray y t (↑k+1) := by
    induction s with
    | refl =>
      rw [Carrier.advance,Carrier.advance,
        show (↑k:Int)+1-2=↑k-1 by omega,Int.add_sub_cancel,
        p u l (by omega),q u l (by omega),e,localRule,localRule,Bool.true_or,Bool.true_or]
    | step s ih =>
      rename_i v
      have r : a≤v := Nat.le_trans l (Nat.le_trans (Nat.le_succ _) s)
      rw [Carrier.advance,Carrier.advance,
        show (↑k:Int)+1-2=↑k-1 by omega,Int.add_sub_cancel,
        p v r (by omega),q v r (by omega),ih (by omega)]
  exact fun t z n => g t (by omega) n

theorem spread (s : Segment y i j) (w : Window x y i b) (l : i≤k) (h : k<j) :
    On x y (16*(k-i)) b (↑k-1) ∧ On x y (16*(k-i)) b k := by
  induction l with
  | refl => simpa using w
  | step l ih =>
    rename_i k
    have z : i≤k := l
    obtain ⟨p,q⟩ := ih (by omega)
    obtain ⟨v,e⟩ := s.highs k z (by omega)
    have f := period s k (v/16) (v%16) (by omega)
    rw [Nat.mod_add_div] at f
    have g := (period s k (k-i) (v%16) (by omega)).trans (f.symm.trans e)
    rw [Int.natCast_succ,Int.add_sub_cancel,show 16*(k+1-i)=16*(k-i)+16 by omega]
    exact ⟨fun t a c => q t (by omega) c,once p q _ (by omega) (by omega) g⟩

theorem exposed (s : Segment y i j) (w : Window x y i b)
    (k r u : Nat) (l : i≤k) (h : k<j) (v : k-i≤r) (z : u+16*r≤b) :
    ray x (u+16*r) k=ray y u k :=
  ((spread s w l h).2 _ (by omega) z).trans (period s k r u h)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
