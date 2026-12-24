import Rule30.CouplerStripeBankDegreeRepeat

/-! Every prepared row executes the same odd table once per four ticks. One complete sweep supplies every live input, including both target values. The table and phase need no recomputation as the row runs. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def command (n : Nat) := delta (choose 0 n) n 0 1

theorem odd (n : Nat) : parity n (command n)=true := by
  simpa [command] using rising 0 n 0

theorem recurrent {x : Row} {t n m : Nat} {w : Word} {b : Bool}
    (h : installed x t m w b) (l : n≤m) {s : Nat} (a : t≤s)
    (p : s%4=choose 0 n%4) :
    let f := command n
    let v := record x s
    ray x s (↑(tap n)-1)=false ∧
    ray x s (↑(tap n)-2)=f v ∧
    ray x (s+1) (tap n)=(v n ^^ f v) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  have d := write (renewed h u) l
  rw [equalPhase p] at d
  exact d

theorem repeated (m : Nat) (z : Word) (n : Nat) (l : n≤m) (u : Nat) (w : Word) :
    ∃k : Nat,k<2^(n+1) ∧
      let x := prepare m z
      let s := choose 0 n+4*u+4*k
      (∀i : Nat,i≤n → ray x s (tap i)=w i) ∧
      ray x s (↑(tap n)-1)=false ∧
      ray x s (↑(tap n)-2)=command n w ∧
      ray x (s+1) (tap n)=(w n ^^ command n w) := by
  have h := start m z
  obtain ⟨k,b,d⟩ := sweep h (choose 0 n+4*u) w (n+1) (by omega)
  rw [Nat.zero_add] at d
  let s := choose 0 n+4*u+4*k
  have e : s%4=choose 0 n%4 := by unfold s;omega
  have c := recurrent h l (Nat.zero_le s) e
  dsimp only at c
  have r : command n (record (prepare m z) s)=command n w :=
    lowerOnly (fun j a => d j (by omega))
  have a : record (prepare m z) s n=w n := d n (by omega)
  rw [r,a] at c
  exact ⟨k,b,fun i v => d i (by omega),c⟩

theorem compareAt {n i : Nat} (l : i<n) (b : Bool) (u : Nat) :
    let t := choose 0 n+4*u
    ∃w z : Word,
      let x := caseRow n t w
      let y := caseRow n t z
      (∀j : Nat,j<n → j≠i → ray x t (tap j)=ray y t (tap j)) ∧
      ray x t (tap i)≠ray y t (tap i) ∧
      ray x t (tap n)=b ∧ ray y t (tap n)=b ∧
      ray x (t+1) (tap n)≠ray y (t+1) (tap n) := by
  dsimp only
  exact distinction l b (by simpa only [Nat.zero_add] using rising 0 n u)

end Rule30.WriteChain.Bank.Degree
