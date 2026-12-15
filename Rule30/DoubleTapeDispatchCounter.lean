import Rule30.DoubleTapeDispatchTimed
import Rule30.TwoColumnHeightFour
import Rule30.TwoReachLatch

/-! A first reply on a single site and recurring physical arithmetic
on the same finite two-counter installation. The read locations
relative to the first tag are independent of the table, inputs and
horizon. Any proved cutoff removes the external horizon. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Counter
open Two
open Two.Ray (Table)
open Two.Column.Path (complete covers clock_bound)
set_option Elab.async false

def Reports (x : Row) (P : Prop) :=
  (accepted x ↔ P) ∧ ∃ t q p, First x 0 t q ∧ (q=true ↔ P) ∧
  ∀ k, let y := run x (t+16+8*k)
       let a : Int := 8-8*k
       Live y a q (cycle p k) ∧ Feedback y a q ∧
       (y (270-8*k)=false ↔ P) ∧
       ((B x t k || B x t (k+1))=true ↔ P) ∧
       ((A x t k || A x t (k+1))=true ↔ ¬P)

theorem report {x : Row} {q : Bool} {P : Prop} (h : Locked x q) (e : q=true ↔ P) :
    Reports x P := by
  obtain ⟨t,f,p,u⟩ := h
  refine ⟨f.accepts.trans e,t,q,p,f,e,?_⟩
  intro k
  have g := u.positions k
  obtain ⟨b,a⟩ := u.test k
  have s := (u.observe k).2.2.2
  refine ⟨g,g.feedback,?_,?_,?_⟩
  · rw [s,show ((!q)=false)=(q=true) by cases q <;> decide]
    exact e
  · rw [b]
    exact e
  rw [a,←e]
  cases q <;> decide

variable {m : Nat}

def program (p : Table m) (s : Two.Ray.State m) (h : Nat) : Code :=
  ⟨[],Two.Feedback.Five.Latch.tape (Two.Reach.Fast.script true p s h),fun a => decide (a=0),0⟩

def row (p : Table m) (s : Two.Ray.State m) (h : Nat) := (program p s h).row 4

def bound (m h : Nat) := 11600+468*((2*(m+1)+5)*Reach.Pool.cap m h)

theorem finite (p : Table m) (s : Two.Ray.State m) (h : Nat) :
    (∀ i<0, row p s h i=Dispatch.left i) ∧
    (∀ i≥(bound m h:Int), row p s h i=false) ∧
    8*(program p s h).delay+1≤bound m h := by
  let c := program p s h
  have turns : c.turns=2*Two.Reach.Fast.count true s.pc h := by
    change 0+(Two.Feedback.Five.Latch.tape (Two.Reach.Fast.script true p s h)).cost=_
    rw [Two.Feedback.Five.Latch.cost,Two.Reach.Fast.length,Nat.zero_add]
  have size := Two.Reach.Fast.quadratic s.pc h
  unfold Two.Reach.Fast.turns at size
  have top : c.turns≤2*((2*(m+1)+5)*Reach.Pool.cap m h) := by omega
  have amount : Direction.Cascade.width c.amount=1 := by
    change Direction.Cascade.width 0=1
    rw [Direction.Cascade.width,Nat.log2_zero]
  have drift : Two.Feedback.Five.OutPort.drift c.banks=0 := rfl
  obtain ⟨l,u⟩ := c.patch 4
  have width : c.lastSite≤bound m h ∧ 8*c.delay+1≤bound m h := by
    unfold Code.lastSite Code.displacement Dispatch.origin Code.line Code.offset
      Code.delay Code.periods Code.duration Code.ticks bound
    rw [amount,drift]
    omega
  exact ⟨l,fun _ hi => u _ (Int.le_trans width.1 hi),width.2⟩

theorem bounded (p : Table m) (s : Two.Ray.State m) (h : Nat) :
    Reports (row p s h) (∃ i, i≤h ∧ stopped p (iterateSource (Two.step p) s i)) := by
  apply report ((program p s h).locked 4)
  rw [Code.result,Bool.and_eq_true,decide_eq_true_eq]
  change (decide ((Two.Feedback.Five.Latch.tape (Two.Reach.Fast.script true p s h)).action 4=0)=true ∧ 0=0) ↔ _
  rw [decide_eq_true_eq,Two.Reach.Fast.terminal,and_iff_left (show 0=0 from rfl)]

theorem cutoff (p : Table m) (s : Two.Ray.State m) {b h : Nat}
    (e : complete s.pc b h) (l : covers s b) :
    Reports (row p s h) (Halts (Two.step p) (stopped p) s) := by
  have eq : Halts (Two.step p) (stopped p) s ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (Two.step p) s i) := by
    constructor
    · intro g
      obtain ⟨i,lt,u⟩ := (clock_bound p s b e l).mp g
      exact ⟨i,Nat.le_of_lt lt,u⟩
    exact fun ⟨i,_,u⟩ => ⟨i,u⟩
  rw [eq]
  exact bounded p s h

theorem four (p : Table 3) (s : Two.Ray.State 3) :
    Reports (row p s (40*(max s.x s.y+1))) (Halts (Two.step p) (stopped p) s) :=
  cutoff p s (Column.Path.Height.four _ _) ⟨by omega,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Counter
