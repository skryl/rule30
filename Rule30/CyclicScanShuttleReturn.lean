import Rule30.CyclicScanShuttleVisit

/-! Every displayed input is the corresponding cyclic-tag head, and the
physical output is the word appended after three deletions. The very same
word is read back after one whole pass, for every position in every pass. -/
namespace Rule30.CyclicScan.Shuttle.Queue
open ForwardLoom.Braid
open Twin (Bits Update)
open Routing.Op (LeftEq)
open CTS
set_option Elab.async false

variable {x : Row} {v : List Bool} {z : Bits} {i r : Nat}

theorem seenAdd (x : Row) (j k : Nat) : seen x (j+k)=seen (visit x j) k := by
  rw [seen,tick,Nat.mul_add,Nat.add_assoc,run_add]
  rfl

theorem sentAdd (x : Row) (j k : Nat) : sent x (j+k)=sent (visit x j) k := by
  rw [sent,tick,Nat.mul_add,Nat.add_assoc,run_add]
  rfl

theorem heads (v : List Bool) (z : Bits) (e : Row) (r : Nat) (l : i<span v) :
    seen (seed v z e) (span v*r+i)=block (symbol v (turns z r) i) ∧
    sent (seed v z e) (span v*r+i)=block (!(symbol v (turns z r) i)) := by
  rw [seenAdd,sentAdd]
  exact ((active v z e r).reaches (Nat.le_of_lt l)).pins l

theorem causalStep (v : List Bool) (z : Bits) (e : Row) (r : Nat) (l : i<span v) :
    let u := seed v z e
    let j := span v*r+i
    let s := head v (turns z r) i
    current v z (3*j)=beginTape (seen u j++s) ∧
    current v z (3*j+3)=beginTape (s++sent u j) := by
  dsimp only
  obtain ⟨a,b⟩ := heads v z e r l
  rw [a,b,tape _ _ _ (Nat.le_of_lt l),before _ _ l,
    show 3*(span v*r+i)+3=3*(span v*r+(i+1)) by omega,tape _ _ _ (by omega),after _ _ l]
  exact ⟨rfl,rfl⟩

theorem fresh (v : List Bool) (z : Bits) (i : Nat) :
    symbol v (roll z) i=(!(symbol v z i)) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [symbol,symbol,roll]
    exact (show ∀a b : Bool,(a ^^ (!b))=(!(a ^^ b)) by decide) _ _

theorem returns (v : List Bool) (z : Bits) (e : Row) (r : Nat) (l : i<span v) :
    seen (seed v z e) (span v*(r+1)+i)=sent (seed v z e) (span v*r+i) := by
  rw [(heads v z e (r+1) l).1,(heads v z e r l).2,turns,fresh]

theorem every (v : List Bool) (z : Bits) (e : Row) (j : Nat) :
    let x := seed v z e
    (∃s,current v z (3*j)=beginTape (seen x j++s) ∧
      current v z (3*j+3)=beginTape (s++sent x j)) ∧
    seen x (j+span v)=sent x j := by
  have a : 0<span v := by unfold span;omega
  have l := Nat.mod_lt j a
  have h := causalStep v z e (j/span v) l
  have g := returns v z e (j/span v) l
  have u := Nat.div_add_mod j (span v)
  dsimp only at h
  rw [Nat.mul_succ,show span v*(j/span v)+span v+j%span v=j+span v by omega,u] at g
  rw [u] at h
  exact ⟨⟨_,h⟩,g⟩

theorem clocked (v : List Bool) (j : Nat) : clock (feed v) 0 j=tick j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [clock,ih,tick,tick,Nat.mul_succ]
    rfl

theorem western (v : List Bool) :
    ∃u d : Nat,0<d ∧ u+d≤tick (span v)+2^(2*tick (span v)) ∧
      ∀z : Bits,∀e : Row,∀i : Int,i≤ -1-↑u → seed v z e (i-d)=seed v z e i := by
  have h := (periodic v).west
  rw [Nat.zero_add,clocked] at h
  exact h

end Rule30.CyclicScan.Shuttle.Queue
