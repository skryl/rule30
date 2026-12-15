import Rule30.ForwardLoomBendCell

/-! A bit is read, written to a lower address and reread at the
same address. A complementary bit is now available at the writer.
It undergoes a second round without resetting any cells. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile HiddenTile.Cascade

theorem unchanged (x : Row) (j : Int) : set x j (x j)=x := by
  funext i
  rw [Cascade.set]
  split
  · congr;omega
  rfl

def Round (x : Row) (j : Int) (b : Bool) : Prop :=
  x j=b ∧ run x 6 (j-4)=b ∧ run x 10 j=b ∧
  ∀ u : Bool,run (set (run x 6) (j-4) u) 4 j=u

variable {x : Row} {j : Int} {a : Bool}

theorem roundTrip (h : x j=a) (out : run x 6 (j-4)=a) (back : run x 10 j=a) :
    Round x j a := by
  refine ⟨h,out,back,?_⟩
  intro u
  rw [show 10=6+4 by decide,run_add] at back
  by_cases e : a=u
  · rw [← e,← out,unchanged,back,out]
  have l : Rightmost (set (run x 6) (j-4) u) (run x 6) (j-4) := by
    constructor
    · rw [Cascade.set,if_pos rfl,out]
      exact Ne.symm e
    intro i hi
    rw [Cascade.set,if_neg (by omega)]
  have z := (l.after 4).1
  rw [show j-4+↑(4:Nat)=j by omega,back] at z
  cases a <;> cases u <;> simp_all

theorem Next.returning (h : Next x a) (u : Bool) :
    Round (set x (-4) u) (-4) u := by
  obtain ⟨g,k⟩ := h.transfer u
  exact roundTrip (by rw [Cascade.set,if_pos rfl]) g k

theorem Next.natural (h : Next x a) : Round x (-4) (!a) := by
  have e := h.returning (x (-4))
  rw [unchanged,h.bits.2] at e
  exact e

theorem Port.program (h : Port x a) (u : Bool) :
    let y := set x 0 u
    Round y 0 u ∧ Next (run y 10) u ∧ Round (run y 10) (-4) (!u) := by
  obtain ⟨g,k⟩ := h.transfer u
  exact ⟨roundTrip (by rw [Cascade.set,if_pos rfl]) g k.bits.1,k,k.natural⟩

theorem Port.natural (h : Port x a) :
    Round x 0 a ∧ Next (run x 10) a ∧ Round (run x 10) (-4) (!a) := by
  have e := h.program (x 0)
  dsimp only at e
  rw [unchanged,h.bit] at e
  exact e

theorem physical (n : Nat) (a : Bool) :
    let x := seed n a
    let t := date n
    run x t 0=a ∧ run x (t+6) (-4)=a ∧ run x (t+10) 0=a ∧
    run x (t+10) (-4)=(!a) ∧ run x (t+16) (-8)=(!a) ∧ run x (t+20) (-4)=(!a) := by
  obtain ⟨h,_,k⟩ := (dock n a).natural
  dsimp only
  rw [show date n+16=date n+10+6 by omega,show date n+20=date n+10+10 by omega]
  simp only [run_add]
  exact ⟨h.1,h.2.1,h.2.2.1,k.1,k.2.1,k.2.2.1⟩

end Rule30.ForwardLoom.Bend
