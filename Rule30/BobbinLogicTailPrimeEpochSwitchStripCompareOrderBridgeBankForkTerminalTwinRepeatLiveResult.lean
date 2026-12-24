import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveStorage

/-! On one orbit the value computed by the initial NOR
chooses every subsequent outlet and every type of contact.
The pulse times and both exteriors are independent of the data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray)

def instruction (x : Row) (q : Bool) :=
  if q then ray x 85533 229337=true ∧ ray x 85534 229338=(!ray x 85533 229336)
  else ray x 14798 87867=(!x 87867)

theorem contact {x : Row} {q : Bool} (s : staged x q) (h : present x true) :
    instruction x q := by
  cases q
  · exact short s h
  exact ⟨arrival s h,long s h⟩

theorem controls (c d : Bool) (e : Row) (n : Nat) (l : turn (n+1)=true) :
    let x := pins c d e
    let y := board x (n+1)
    let q := y 58287
    selectAt x n (dest q) ∧
    instruction y q ∧
    release x (n+1) 58287=(!q) ∧
    selectAt x (n+1) (dest (!q)) := by
  have a := actual c d e n
  have u := current c d e (n+1)
  rw [l] at a u
  dsimp only at *
  have f : release (pins c d e) (n+1) 58287=(!board (pins c d e) (n+1) 58287) := a.1
  refine ⟨?_,?_,f,?_⟩
  · rw [read (ready c d e n)]
    exact address c d e n
  · rw [read (ready c d e n)]
    exact contact (stagedAt c d e n) u
  rw [←f]
  exact a.2

theorem fromGate (c d : Bool) (e : Row) (n : Nat) :
    let x := pins c d e
    let q := ray x 3 58287
    (board x (4*n+1) 58287=q ∧ instruction (board x (4*n+1)) q) ∧
    (board x (4*n+3) 58287=(!q) ∧ instruction (board x (4*n+3)) (!q)) := by
  have r : stored (nor c d) (4*n)=nor c d := by rw [stored,if_pos (by omega)]
  have s : stored (nor c d) (4*n+2)=(!nor c d) := by rw [stored,if_neg (by omega)]
  have g : turn (4*n+1)=true := by rw [turn,decide_eq_true (by omega)]
  have h : turn (4*n+3)=true := by rw [turn,decide_eq_true (by omega)]
  have a := controls c d e (4*n) g
  have b := controls c d e (4*n+2) h
  dsimp only at a b
  have v := (read (ready c d e (4*n))).trans r
  have w := (read (ready c d e (4*n+2))).trans s
  rw [v] at a
  rw [w] at b
  dsimp only
  rw [initialGate]
  exact ⟨⟨v,a.2.1⟩,w,b.2.1⟩

theorem separates (a b c d : Bool) (e f : Row) (n : Nat) (h : nor a b≠nor c d) :
    dest (board (pins a b e) (n+1) 58287)≠dest (board (pins c d f) (n+1) 58287) := by
  rw [read (ready a b e n),read (ready c d f n)]
  apply (show ∀q r : Bool,q≠r → dest q≠dest r by decide)
  rw [stored,stored]
  split
  · exact h
  exact fun g => h (Bool.not_inj g)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
