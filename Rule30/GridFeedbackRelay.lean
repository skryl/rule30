import Rule30.GridFeedbackLocal
import Rule30.GridFeedbackRelayCode

/-!
A 39-toggle program makes the value of a four-input table control
the next enable bit. The table and program are fixed before the
data or any of the additional operands are chosen.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input Batch input board awake result target slice lanes)
open Wire (Digits)
open Plan.Packed (ones ones_bit)

def install (k : Key) (s : Input) (w : Digits) := board relayCode 39 k s w

def Check (s : Input) : Prop :=
  let z := result relayCode s 39 49 5
  slice z 0=target s ∧ (slice z 1 ||| slice z 2)=ones lanes ∧
    ((slice z 1 &&& slice z 2) &&& (slice z 3 ||| slice z 4))=0

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem batch0 : ∀ i : Batch, Check (input 0 i) := by
  unfold Check
  decide +kernel

theorem batch1 : ∀ i : Batch, Check (input 1 i) := by
  unfold Check
  decide +kernel

theorem batch2 : ∀ i : Batch, Check (input 2 i) := by
  unfold Check
  decide +kernel

theorem batch3 : ∀ i : Batch, Check (input 3 i) := by
  unfold Check
  decide +kernel

theorem check : ∀ s,Check s := Logic.groups _ batch0 batch1 batch2 batch3

theorem ready (k : Key) (s : Input) (w : Digits) :
    let x := run (install k s w) 49
    x 1=Logic.value k s ∧ awake x=true ∧ left x=false ∧ right x= !x 2 := by
  let x := run (install k s w) 49
  let z := result relayCode s 39 49 5
  have g := check s
  unfold Check at g
  dsimp only at g
  obtain ⟨r,u,v⟩ := g
  have f (j : Nat) (h : j<5) :
      (slice z j).testBit k.val=x (1+↑j) := by
    have q := Logic.slice_bit relayCode 39 k s w 49 5 j h
    rw [show -(↑(39:Nat):Int)-9+↑(49:Nat)=1 by decide] at q
    exact q
  let take := fun i : Nat => i.testBit k.val
  have a := congrArg take r
  have b := congrArg take u
  have c := congrArg take v
  dsimp only [take] at a b c
  rw [f _ (by decide),Logic.target_bit] at a
  rw [Nat.testBit_or,ones_bit,decide_eq_true (show k.val<lanes from k.isLt),
    f _ (by decide),f _ (by decide)] at b
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,
    f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)] at c
  refine ⟨a,b,?_⟩
  have lemma : ∀ d e f g : Bool,(d || e)=true → ((d && e) && (f || g))=false →
      let mu := (f || g) && (e ^^ !d)
      mu=false ∧ ((e || f) && (d ^^ !mu))= !d := by decide
  exact lemma _ _ _ _ b c

end Rule30.Grid.Feedback
