import Rule30.DoubleTapeThreeBorrowEdit

/-!
Two successive physical binary subtractions, with the first zero
test changing the second enable while retaining the original label.
A one-cell edit inside the first arithmetic operation changes the
second write by exactly one whenever its fresh operand is positive.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Borrow
open Two.Feedback.Five.PairLatch (value)
set_option Elab.async false

def testX (w : List Bool) : Borrow :=
  ⟨w,fun _ => true,fun q b => pc (q ^^ b)⟩
def writeY (w : List Bool) : Borrow :=
  ⟨w,id,fun q _ => pc q⟩
def issue (w : List Bool) (q : Bool) := q ^^ decide (value w=0)

theorem first (w : List Bool) (q : Bool) :
    (testX w).next q=pc (issue w q) := by
  rw [next,test,amount,testX,issue]
  simp

theorem second (w : List Bool) (q : Bool) : (writeY w).next q=pc q := rfl

variable {x : Row} {s : Cycle.Stream} {i : Nat} {q : Bool} {w v u r : List Bool}

theorem pair (a : Cycle.Ready s i x (pc q))
    (f : s i=(testX w).op) (g : s (i+1)=(writeY v).op) :
    let y := run x (testX w).op.period
    let z := run y (writeY v).op.period
    (testX w).Trace x q ∧ (writeY v).Trace y (issue w q) ∧
    borrow y 0=issue w q ∧ Cycle.Ready s (i+2) z (pc (issue w q)) := by
  obtain ⟨t,h⟩ := live a f
  rw [first] at h
  obtain ⟨b,c⟩ := live h g
  exact ⟨t,b,b.enable,c⟩

theorem guardedPair {m : Nat} (a : Safe.Site m s i x (pc q))
    (f : s i=(testX w).op) (g : s (i+1)=(writeY v).op) :
    let y := run x (Safe.period m s i)
    let z := run y (Safe.period m s (i+1))
    (testX w).Trace (run x (Safe.wait m)) q ∧
    (writeY v).Trace (run y (Safe.wait m)) (issue w q) ∧
    Safe.Site m s (i+2) z (pc (issue w q)) := by
  obtain ⟨t,h⟩ := guarded a f
  rw [first] at h
  obtain ⟨b,c⟩ := guarded h g
  exact ⟨t,b,c⟩

theorem positive (a : (writeY w).Trace x q) (gt : 0<value w) :
    (writeY w).written x+q.toNat=value w := by
  have e := a.balance
  have z : (writeY w).test q=false := by
    change (q && decide (value w=0))=false
    simp [Nat.ne_of_gt gt]
  rw [z,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at e
  exact e

theorem sensitive (a : Cycle.Ready s i x (pc q))
    (f : s i=(testX w).op) (g : s (i+1)=(writeY v).op)
    (eq : w=u++(false::r)) (lo : value w=0) (gt : 0<value v) :
    let y := run x (testX w).op.period
    let z := (testX w).edited x u.length
    (writeY v).Trace y (!q) ∧ (writeY v).Trace z q ∧
    (writeY v).incoming y=(writeY v).incoming z ∧
    (if q then (writeY v).written y=(writeY v).written z+1
     else (writeY v).written z=(writeY v).written y+1) ∧
    Cycle.Ready s (i+2) (run y (writeY v).op.period) (pc (!q)) ∧
    Cycle.Ready s (i+2) (run z (writeY v).op.period) (pc q) := by
  have p := a.prepared
  rw [f] at p
  have z := (testX w).zero p a.2 (u:=u) (v:=r) eq lo
  have r : Cycle.Ready s (i+1) ((testX w).edited x u.length) (pc q) := by
    have e : (testX w).route q (!(testX w).enable q)=pc q := by
      cases q <;> rfl
    rw [e] at z
    exact z
  obtain ⟨_,b,_,h⟩ := pair a f g
  rw [show issue w q=(!q) by rw [issue,lo];cases q <;> rfl] at b h
  obtain ⟨c,d⟩ := live r g
  refine ⟨b,c,b.opened.trans c.opened.symm,?_,h,d⟩
  have e := positive b gt
  have j := positive c gt
  cases q <;> simp at e j ⊢ <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Borrow
