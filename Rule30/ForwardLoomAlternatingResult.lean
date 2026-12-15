import Rule30.ForwardLoomAlternatingRun

/-! Exact role of the tag on both tie classes. All inputs show
the same eight lower cells at the test, followed by one differing
site. The comparison uses a separate orbit from that test. -/
namespace Rule30.ForwardLoom.Alternating
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (mark)
open Trim (exampleTable exampleCode)

theorem tag (n m k : Nat) (a : k≤n) (c : k≤m) :
    let y := run (encode.row (tape n m)) (816+286*k)
    y (12+143*↑(n-k:Nat))=(!mark k) ∧ y (10+143*↑(n-k:Nat))=false :=
  (synced n m k a c).2.1.read

theorem contact (n : Nat) :
    let y := run (encode.row (tape n n)) (816+286*n)
    Center.Reverse.word y 4 8=0x12 ∧ y 12=(!mark n) ∧ y 13=true ∧
    (n%2=0 → Rotor.Front.Pair.Compass.Queue.Flare.first y 16 ∧ ¬rings (Copy.flip y 12)) ∧
    (n%2=1 → ¬rings y ∧ Rotor.Front.Pair.Compass.Queue.Flare.first (Copy.flip y 12) 16) := by
  rw [row,show 816+286*n=Toggle.due (Relay.depth 0) n from rfl]
  have h := Toggle.carried 0 n
  exact ⟨h.1.2.1,h.2,h.1.2.2,Toggle.switch 0 n⟩

theorem repeats (n i : Nat) (e : n%2=1) :
    Triad.view exampleTable rfl (iterateSource exampleTable.advance
      (exampleTable.start (tape n n)) (n+1+i))=(1,[1,1,1,1]) := by
  have p := (synced n n n (by omega) (by omega)).1
  rw [Triad.along,start,Nat.sub_self,show mark n=true from decide_eq_true e] at p
  change iterateSource (Triad.step exampleCode) (state n n false) n=state 0 0 true at p
  rw [Triad.along,start,show Triad.table exampleTable rfl=exampleCode from rfl]
  have plus (x : Triad.State) (k j : Nat) :
      iterateSource (Triad.step exampleCode) x (k+j)=
      iterateSource (Triad.step exampleCode) (iterateSource (Triad.step exampleCode) x k) j := by
    induction k generalizing x with
    | zero => rw [Nat.zero_add];rfl
    | succ k ih => rw [Nat.succ_add];exact ih _
  rw [Nat.add_assoc,plus,p,Nat.add_comm 1 i,iterateSource,tieOff.1]
  induction i with
  | zero => rfl
  | succ i ih => rw [iterateSource,tieOff.2,ih]

end Rule30.ForwardLoom.Alternating
