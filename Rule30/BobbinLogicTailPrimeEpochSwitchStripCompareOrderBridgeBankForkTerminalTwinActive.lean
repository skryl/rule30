import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinWindow

/-! The memory phase chooses the first physical disagreement
in a returning interval. This statement uses only a finite
time window, so it also applies before an eventual reload. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray)
set_option maxHeartbeats 1500000

def delay (r : Nat) := 16*(171051+r)

def Valid (x : Row) (q : Bool) (r : Nat) :=
  Window x (tape (ref q)) 58287 (delay r+16)

variable {q : Bool} {x : Row} {r : Nat}

theorem range (q : Bool) : 58289≤dest q ∧ dest q≤229338 := by cases q <;> decide

theorem readAt (h : Valid x q r) (k u : Nat) (a : 58287≤k) (b : k<dest q) (l : u≤16) :
    ray x (delay r+u) k=ray (tape (ref q)) u k := by
  have v := (range q).2
  rw [Nat.add_comm]
  exact exposed (verify _ _ _ (accepted q)) h _ (171051+r) _ a b
    (by omega) (by unfold delay;omega)

theorem guard (q : Bool) (t : Nat) : ray (tape (ref q)) t (↑(dest q)-1)=false := by
  have g := verify _ _ _ (accepted q)
  have b := g.terminal.guard (t:=t+16*dest q) (by omega)
  have p := period g (dest q-1) (dest q) t (by have := range q;omega)
  rw [show (↑(dest q-1):Int)=↑(dest q)-1 by have := range q;omega] at p
  exact p.symm.trans b

theorem differ (q : Bool) :
    ray (tape (ref q)) 16 (dest q)=(!ray (tape (ref q)) 0 (dest q)) := by
  rw [atRay,atRay]
  cases q <;> decide +kernel

theorem phase (h : Valid x q r) (u : Nat) (l : u≤16) :
    (ray x (delay r+u) (dest q) ^^ ray (tape (ref q)) u (dest q))=
    (ray x (delay r) (dest q) ^^ ray (tape (ref q)) 0 (dest q)) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have a := range q
    have f := readAt h (dest q-2) u (by omega) (by omega) (by omega)
    have g := readAt h (dest q-1) u (by omega) (by omega) (by omega)
    rw [show (↑(dest q-1):Int)=↑(dest q)-1 by omega] at g
    rw [show (↑(dest q-2):Int)=↑(dest q)-2 by omega] at f
    rw [←Nat.add_assoc,Carrier.advance,Carrier.advance (tape (ref q)) u,
      f,g,guard,localRule,localRule,Bool.false_or,Bool.false_or]
    exact (show ∀a b c d : Bool,(b ^^ c)=d → (a ^^ b ^^ (a ^^ c))=d
      by decide) _ _ _ _ (ih (by omega))

theorem firstFlip (h : Valid x q r) :
    (∀k : Nat,58287≤k → k<dest q → ray x (delay r+16) k=ray x (delay r) k) ∧
    ray x (delay r+16) (dest q)=(!ray x (delay r) (dest q)) := by
  constructor
  · intro k a b
    have z := period (verify _ _ _ (accepted q)) k 1 0 b
    exact (readAt h k 16 a b (by decide)).trans
      (z.trans (readAt h k 0 a b (by decide)).symm)
  have g := phase h 16 (by decide)
  rw [differ] at g
  exact (show ∀a b c : Bool,(a ^^ (!c))=(b ^^ c) → a=(!b) by decide) _ _ _ g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
