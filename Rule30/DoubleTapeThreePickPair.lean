import Rule30.DoubleTapeThreePickEdit

/-!
One low tape supports both conditional routes, including a complete
second dual scan. Changing one written bit in the first selected zero
word exchanges the decremented and untouched banks of the next scan.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Pick
open Two.Feedback.Five.Pick (Digit Word value)
open Borrow (pc)
set_option Elab.async false

def dispatch (w : Word) : Pick :=
  ⟨w,fun _ => true,fun q b => pc (q ^^ b)⟩
def issue (w : Word) (q : Bool) := q ^^ decide (value w q=0)

theorem result (w : Word) (q : Bool) :
    (dispatch w).next q=pc (issue w q) := by
  rw [next,test,amount,dispatch,issue]
  simp

variable {x : Row} {s : Cycle.Stream} {i : Nat} {q : Bool} {w v u r : Word} {d : Digit}

theorem pair (a : Cycle.Ready s i x (pc q))
    (f : s i=(dispatch w).op) (g : s (i+1)=(dispatch v).op) :
    let y := run x (dispatch w).op.period
    let z := run y (dispatch v).op.period
    (dispatch w).Trace x q ∧ (dispatch v).Trace y (issue w q) ∧
    Cycle.Ready s (i+2) z (pc (issue v (issue w q))) := by
  obtain ⟨t,h⟩ := live a f
  rw [result] at h
  obtain ⟨b,c⟩ := live h g
  rw [result] at c
  exact ⟨t,b,c⟩

theorem guardedPair {m : Nat} (a : Safe.Site m s i x (pc q))
    (f : s i=(dispatch w).op) (g : s (i+1)=(dispatch v).op) :
    let y := run x (Safe.period m s i)
    let z := run y (Safe.period m s (i+1))
    (dispatch w).Trace (run x (Safe.wait m)) q ∧
    (dispatch v).Trace (run y (Safe.wait m)) (issue w q) ∧
    Safe.Site m s (i+2) z (pc (issue v (issue w q))) := by
  obtain ⟨t,h⟩ := guarded a f
  rw [result] at h
  obtain ⟨b,c⟩ := guarded h g
  rw [result] at c
  exact ⟨t,b,c⟩

theorem positive (a : (dispatch w).Trace x q) (gt : 0<value w q) :
    (dispatch w).written x q+1=value w q := by
  have e := a.selected
  have z : (dispatch w).test q=false := by
    change (true && decide (value w q=0))=false
    simp [Nat.ne_of_gt gt]
  rw [z,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at e
  exact e

theorem sensitive (a : Cycle.Ready s i x (pc q))
    (f : s i=(dispatch w).op) (g : s (i+1)=(dispatch v).op)
    (eq : w=u++(d::r)) (lo : value w q=0) (gt : ∀ t, 0<value v t) :
    let y := run x (dispatch w).op.period
    let z := (dispatch w).edited x u.length q
    (dispatch v).Trace y (!q) ∧ (dispatch v).Trace z q ∧
    (dispatch v).incoming y=(dispatch v).incoming z ∧
    (dispatch v).written y q=(dispatch v).written z q+1 ∧
    (dispatch v).written y (!q)+1=(dispatch v).written z (!q) ∧
    Cycle.Ready s (i+2) (run y (dispatch v).op.period) (pc (!q)) ∧
    Cycle.Ready s (i+2) (run z (dispatch v).op.period) (pc q) := by
  have p := a.prepared
  rw [f] at p
  have z := (dispatch w).selected p a.2 (u:=u) (v:=r) (d:=d) eq lo
  have e : Cycle.Ready s (i+1) ((dispatch w).edited x u.length q) (pc q) := by
    have k : (dispatch w).route q (!(dispatch w).enable q)=pc q := by
      cases q <;> rfl
    rw [k] at z
    exact z
  obtain ⟨_,b,h⟩ := pair a f g
  obtain ⟨c,j⟩ := live e g
  have out (t : Bool) : issue v t=t := by simp [issue,Nat.ne_of_gt (gt t)]
  rw [show issue w q=(!q) by rw [issue,lo];cases q <;> rfl] at b h
  rw [out] at h
  rw [result,out] at j
  have u := b.untouched
  rw [Bool.not_not] at u
  exact ⟨b,c,funext (fun t => (b.opened t).trans (c.opened t).symm),
    u.trans (positive c (gt _)).symm,(positive b (gt _)).trans c.untouched.symm,h,j⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Pick
