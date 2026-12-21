import Rule30.GridRevisitMajoritySignedZeroClock

/-!
The first five cells of the western memory implement a four-cycle.
At each comparison they are the correct two low bits of its index
in the form required by the Boolean gates.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

private def pattern (h k : Bool) : Nat :=
  if h then (if k then 5 else 13) else (if k then 24 else 0)

def digit (i : Nat) := decide (i%2=1)

variable {s : Tape} {h k : Bool} {x : Row} {p : Int} {b : Bool}
  {r : Nat} {f : Diagonal.Tape}

private theorem matchFive :
    Five s h k ↔ ∀j<5,s j=(pattern h k).testBit j := by
  constructor
  · rintro ⟨a,d,e,g,l⟩ j hj
    have q : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl <;> simp only [a,d,e,g,l] <;>
      cases h <;> cases k <;> rfl
  intro l
  rw [Five,l _ (by decide),l _ (by decide),l _ (by decide),l _ (by decide),l _ (by decide)]
  cases h <;> cases k <;> decide

theorem Five.next (g : Five s h k) :
    Five (fillTrace clock.reverse s) (!h) (h ^^ k) := by
  have l (h k : Bool) : Five (Repeat.manyBits clock.reverse (pattern h k)).testBit (!h) (h ^^ k) := by
    unfold Five
    cases h <;> cases k <;> decide +kernel
  apply matchFive.mpr
  intro j hj
  rw [fillLocalMany (matchFive.mp g) _ _ hj,Repeat.many_ok]
  exact (matchFive.mp (l h k)) j hj

theorem four (g : Five s false false) (i : Nat) :
    Five (period s i) (digit i) (digit (i/2)) := by
  induction i with
  | zero => exact g
  | succ i ih =>
    have e : digit (i+1)=(!digit i) ∧ digit ((i+1)/2)=(digit i ^^ digit (i/2)) := by
      unfold digit
      by_cases h : i%2=1 <;> by_cases k : i/2%2=1 <;> simp [h,k] <;> omega
    rw [e.1,e.2,period,Nat.add_comm i 1,append_train,fill_append]
    exact ih.next

theorem cells (r : Nat) (f : Diagonal.Tape) (l : 3≤r) (i : Nat) :
    Five (period (Higher.Shift.stage r f) i) (digit i) (digit (i/2)) := by
  apply four
  unfold Five
  simp only [Higher.Shift.blank _ _ (by omega : 0<2*r),Higher.Shift.blank _ _ (by omega : 1<2*r),
    Higher.Shift.blank _ _ (by omega : 2<2*r),Higher.Shift.blank _ _ (by omega : 3<2*r),
    Higher.Shift.blank _ _ (by omega : 4<2*r)]
  decide

theorem Contact.digits {i : Nat}
    (g : Contact x p b (period (Higher.Shift.stage r f) i)) (l : 3≤r) (c : Bool) :
    let y := Rule30.run x 1
    (y (p+1),y (p+2))=(false,b) ∧
      Gate y p b (digit i) (digit (i/2)) ∧
      Gate (HiddenTile.Relay.put y (p+2) c) p c (digit i) (digit (i/2)) :=
  g.controls (cells r f l i) c

end Rule30.Grid.Revisit.Majority.Signed.Zero
