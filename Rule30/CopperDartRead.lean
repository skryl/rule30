import Rule30.CopperDartHeader

/-! At the command with two generated head symbols both operands are the
actual moving rank taps. Their physical separation is calculated on the row. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
open Queue.Binary (parse Move)
variable (sync : Bool) (n : Nat) (a b : Bool)

theorem position {i : Int} {j : Nat}
    (h : Rightmost (frame ((layout sync n b).board a b) (128*2^j))
      ((layout sync n b).board a b) i) :
    (sender sync n a b).tap j+↑(tick sync n b)=i := by
  let p := layout sync n b
  have f := ((sender sync n a b).change j).after (tick sync n b)
  change Rightmost (run (frame (p.seed a b) (128*(5*factor sync n b)*2^j)) p.time)
    (run (p.seed a b) p.time) _ at f
  rw [Fuse.shifted,p.installed,Nat.mul_comm 128,Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (odd sync n b))

theorem ranks :
    let c := sender sync n a b
    let t := tick sync n b
    c.tap (count n+1)+↑t=address sync n a b ∧
      c.tap (count n+2)+↑t=second sync n a b := by
  have h := (layout sync n b).both a b
  refine ⟨position sync n a b h.1,position sync n a b ?_⟩
  rw [Nat.pow_succ 2 (count n+1),←Nat.mul_assoc,Nat.mul_two]
  exact h.2

theorem pins :
    run (seed sync n a b) (tick sync n b) (address sync n a b)=a ∧
    run (seed sync n a b) (tick sync n b) (second sync n a b)=(!b) :=
  (layout sync n b).pins a b

theorem values :
    let c := sender sync n a b
    let y := c.row (epoch n b)
    y (c.tap (count n+1))=a ∧ y (c.tap (count n+2))=(!b) := by
  dsimp only
  change run (seed sync n a b) (tick sync n b)
      ((sender sync n a b).tap (count n+1)+↑(tick sync n b))=a ∧
    run (seed sync n a b) (tick sync n b)
      ((sender sync n a b).tap (count n+2)+↑(tick sync n b))=(!b)
  rw [(ranks sync n a b).1,(ranks sync n a b).2]
  exact pins sync n a b

theorem physical (k : Nat) (i : Int) :
    (sender sync n a b).row (strobe n a b k) i=
      run (seed sync n a b) (time sync n a b k) (i+↑(time sync n a b k)) := rfl

theorem advance (i : Nat) (l : live program (input n a b) (i+1)) :
    let c := sender sync n a b
    let t := strobe n a b i
    let s := current n a b i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c Flag.shape (c.row t) d ↔ d=k) ∧
      t+k=strobe n a b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (table sync n a b) rfl l
  rw [show (Queue.Fast.raw program).length=18 by decide,
    show Queue.Fast.shape program=Flag.shape by decide] at z
  exact z

theorem joint :
    let c := sender sync n a b
    let y := c.row (epoch n b)
    parse c 18 y (count n) (payload n a b)=true ∧
    (∃v,parse c 18 y (count n) (a::b::v)=true) ∧
    (Flag.Contains c y ↔ active a b) ∧
    y (c.tap (count n+1))=a ∧ y (c.tap (count n+2))=(!b) := by
  have h := advance sync n a b _ (Fuse.lives n a b (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [Fuse.common] at h
  have y := h.2.1
  rw [Fuse.generated] at y
  obtain ⟨v,g⟩ := Fuse.generatedPair n a b
  exact ⟨y,⟨v,by rw [←g];exact y⟩,(Flag.decoded h.1).2.symm.trans (Fuse.marked _ _ _),
    values sync n a b⟩

end Rule30.Copper.Dart
