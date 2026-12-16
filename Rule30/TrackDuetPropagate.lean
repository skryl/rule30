import Rule30.TrackDuetAcquire

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000

variable {x : Row} {D : Dates} {E T : Nat} (h : Schedule D)
    (g : Ready x (slot 0)) (l : Tail x E)
    (p : 8*blockTime≤T) (z : blockTime∣T) (w : Band D T)

include p w in
theorem march (x : Row) (n : Nat) (i : Int) (a : ↑n+6≤i) :
    shift (before x D) T (n+1) i=Rule30.step (shift (before x D) T n) i := by
  let d := offset (before x D) T
  have b : d≤3*blockTime := bound _ _
  have e : before x D (T+d+n+1) (i-↑(2*T:Nat))=
      Rule30.step (before x D (T+d+n)) (i-↑(2*T:Nat)) := by
    by_cases r : n≤2*T
    · rw [idle (w (T+d+n) (by omega) (by omega))]
    exact ordinary _ _ _ _ (by omega)
  change before x D (T+d+(n+1)) (i-↑(2*T:Nat))=_
  rw [←Nat.add_assoc,e]
  unfold Rule30.step shift d
  congr 2 <;> omega

include h g l p z w in
theorem follow (n : Nat) :
    let f := before x D
    Rightmost (f (base f T+n)) (shift f T n) (site f E T+↑n) := by
  obtain ⟨b,c⟩ := acquire h g l p z w
  induction n with
  | zero => simpa using c
  | succ n ih =>
    dsimp only at *
    have v := ih.next
    rw [Nat.add_succ,Int.natCast_succ,←Int.add_assoc]
    constructor
    · rw [ordinary _ _ _ _ (by omega),march p w _ _ _ (by omega)]
      exact v.1
    intro i a
    rw [ordinary _ _ _ _ (by omega),march p w _ _ _ (by omega)]
    exact v.2 i a

end Rule30.TrackDuet
