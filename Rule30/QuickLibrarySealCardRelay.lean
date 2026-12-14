import Rule30.QuickLibrarySealCardRun

/-!
Every enabled launch with the first address low feeds a second switch
on the next three rays. Its address is the first switch's new value.
It gets both inputs, holds them through the selection and reloads the
selected write the next time the first address is low.
-/
namespace Rule30.Quick.Seven.Library.Seal.Card
open Braid

structure Active (x : Row) : Prop where
  ready : Ready x false true
  low : (read x 0).1=false

def packet (a : Bits) (d : Bool) : Bits :=
  let (_,b,c) := a
  (!b,c,d ^^ (b && (!c)))

def loadB (x : Row) := read (moving x 43) (-1)

def writeB (x : Row) := read (moving x 109) (-1)

def mixB (x : Row) := read (moving x 179) (-1)

def testB (x : Row) := read (moving x 222) (-1)

private theorem plan (b c d : Bool) :
    let a := (false,b,c)
    let u := index false true a d
    let v := packet a d
    bcd (go seed 43) u=v ∧ bcd (go seed 109) u=flip v ∧
      bcd (go seed 179) u=mix (flip v) ∧ bcd (go seed 222) u=branch (flip v) := by
  decide +revert +kernel

private theorem stages (a : Bits) (d : Bool) (h : a.1=false) :
    let u := index false true a d
    let v := packet a d
    bcd (go seed 43) u=v ∧ bcd (go seed 109) u=flip v ∧
      bcd (go seed 179) u=mix (flip v) ∧ bcd (go seed 222) u=branch (flip v) := by
  rcases a with ⟨a,b,c⟩
  change a=false at h
  subst a
  exact plan b c d

variable {x : Row}

theorem Active.load (g : Active x) : loadB x=packet (read x 0) (raw x) :=
  (g.ready.sample 43).bcdRead.symm.trans (stages _ _ g.low).1

theorem Active.issue (g : Active x) :
    writeB x=flip (loadB x) ∧ mixB x=mix (writeB x) ∧ testB x=branch (writeB x) := by
  obtain ⟨_,a,b,c⟩ := stages _ (raw x) g.low
  have e : writeB x=flip (loadB x) := by
    rw [g.load]; exact (g.ready.sample 109).bcdRead.symm.trans a
  rw [e,g.load]
  exact ⟨rfl,(g.ready.sample 179).bcdRead.symm.trans b,(g.ready.sample 222).bcdRead.symm.trans c⟩

theorem Active.address (g : Active x) :
    (loadB x).1=(read (moving x 6) 0).2.1 ∧ (loadB x).2.1=(read (moving x 6) 0).2.2 ∧
    (writeB x).2.1=((read (moving x 6) 0).2.2 ^^ (!(read (moving x 6) 0).2.1)) := by
  rw [g.issue.1,g.load,g.ready.issue.1]
  simp [flip,packet,g.low]

private theorem two (a : Bits) (d : Bool) (h : a.1=false) :
    let v := apply false true a
    let w := fourth false true a d
    let z := apply false true v
    z.1=false ∧ packet z (fourth false true v w)=Mode.both.commit (packet a d) := by
  rcases a with ⟨a,b,c⟩; decide +revert +kernel

theorem Active.next (g : Active x) : Active (row x 2) ∧
    loadB (row x 2)=Mode.both.commit (loadB x) := by
  have h (m : Nat) :
      read (row x (m+1)) 0=apply false true (read (row x m) 0) ∧
      raw (row x (m+1))=fourth false true (read (row x m) 0) (raw (row x m)) := by
    rw [after]
    exact (g.ready.all m).commit
  have a := h 0
  rw [first] at a
  have b := h 1
  rw [a.1,a.2] at b
  have e := two _ (raw x) g.low
  dsimp only at e
  have y : Active (row x 2) := ⟨g.ready.all 2,by rw [b.1]; exact e.1⟩
  refine ⟨y,?_⟩
  rw [y.load,g.load,b.1,b.2]
  exact e.2

theorem Active.forever (g : Active x) (m : Nat) : Active (row x (2*m)) := by
  induction m with
  | zero => rw [Nat.mul_zero,first]; exact g
  | succ m ih =>
    have eq : row x (2*(m+1))=row (row x (2*m)) 2 := by
      rw [row,row,row,←moving_add,Nat.mul_succ 2,Nat.mul_add]
    rw [eq]
    exact ih.next.1

private theorem persists (y : Bits) :
    let a := y.1
    let n := Mode.both.commit y
    n.1=(!a) ∧ choose a n=choose a (flip y) ∧ choose a (flip n)=choose a (flip y) := by
  rcases y with ⟨a,b,c⟩; decide +revert

theorem Active.reuse (g : Active x) :
    let a := (loadB x).1
    let z := row x 2
    (loadB z).1=(!a) ∧ choose a (loadB z)=choose a (writeB x) ∧
    choose a (writeB z)=choose a (writeB x) := by
  dsimp only
  rw [g.issue.1,g.next.1.issue.1,g.next.2]
  exact persists _

/-- Flipping the just-written B changes the second address and the
second C write. The C operand used by that write is identical. -/
theorem Active.editB (g : Active x) :
    let y := edit (moving x 6) (-1)
    (read (moving y 37) (-1)).1=(!(loadB x).1) ∧
    (read (moving y 37) (-1)).2.1=(loadB x).2.1 ∧
    (read (moving y 103) (-1)).2.1=(!(writeB x).2.1) := by
  intro y
  have e : Upper 0 y (moving x 6) := fun k hk => if_neg (by omega)
  obtain ⟨z,a,s⟩ := Seal.lift e
  have ready : Ready z false true := fun k hk => (a k hk).trans (g.ready k hk)
  have b : read (moving z 6) 0=alter false (read (moving x 6) 0) := by
    rw [←show 6+0=6 by rfl,←s 0,moving_zero]
    exact changed _ 0 false
  have low : (read z 0).1=false := by
    have q := congrArg Prod.fst b
    rw [ready.issue.1,g.ready.issue.1] at q
    simpa [alter,flip,g.low] using q
  have v : Active z := ⟨ready,low⟩
  have transfer (k : Nat) : (read (moving y k) (-1)).1=(read (moving z (6+k)) (-1)).1 ∧
      (read (moving y k) (-1)).2.1=(read (moving z (6+k)) (-1)).2.1 := by
    have u := congrArg Prod.snd (s k)
    have b := congrArg Prod.fst u
    have c := congrArg Prod.snd u
    exact ⟨b,c⟩
  rw [(transfer 37).1,(transfer 37).2,(transfer 103).2]
  change (loadB z).1=_ ∧ (loadB z).2.1=_ ∧ (writeB z).2.1=_
  rw [v.address.1,v.address.2.1,v.address.2.2,b,g.address.1,g.address.2.1,g.address.2.2]
  have logic (a : Bits) : (alter false a).2.1=(!a.2.1) ∧ (alter false a).2.2=a.2.2 ∧
      ((alter false a).2.2 ^^ (!(alter false a).2.1))=(!(a.2.2 ^^ (!a.2.1))) := by
    rcases a with ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> decide
  exact logic _

theorem active (b c d : Bool) : Active (initial false true (false,b,c) d) :=
  ⟨initial_ready _ _ _ _,congrArg Prod.fst (initial_literal _ _ _ _).1⟩

theorem compile (a v w : Bool) :
    let x := initial false true (false,!a,v) (w ^^ ((!a) && (!v)))
    Active x ∧ loadB x=(a,v,w) := by
  intro x
  have g : Active x := active _ _ _
  refine ⟨g,?_⟩
  rw [g.load]
  unfold x
  rw [(initial_literal _ _ _ _).1,(initial_literal _ _ _ _).2]
  cases a <;> cases v <;> cases w <;> rfl

end Rule30.Quick.Seven.Library.Seal.Card
