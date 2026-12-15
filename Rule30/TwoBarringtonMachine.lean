import Rule30.TwoBarringtonWire
import Rule30.TwoReach
import Rule30.DoubleLiveRoutePaths

/-!
Bounded halting for every ordinary two-counter table on the same
stationary detector. One installation per horizon, with both alarm
polarities selectable by a single initial site. The graph and command
count are independent of all program entries and both natural inputs.
-/
namespace Rule30.Two.Barrington.Machine
open Ray (State Table Label)
open Feedback.Five (detector)
open Reach (formula)
variable {m : Nat}

def values (p : Table m) (w : List Bool) := Paths.read p (w.count true) (w.count false)
def encoder (p : Table m) (q : Label m) (h : Nat) (b : Bool) :=
  encoding (formula q h) (values p) b
def row (p : Table m) (s : State m) (h : Nat) (b : Bool) :=
  (encoder p s.pc h b).row (Paths.input s.x s.y)

def accepts (p : Table m) (s : State m) (h : Nat) :=
  ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t)

theorem input (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    row p s h b=install (formula s.pc h) (Paths.read p s.x s.y) b := by
  rw [row,encoder,encoded]
  simp [values,Paths.input,List.count_replicate]

theorem pulse (p : Table m) (s : State m) (h t : Nat) (b : Bool) :
    detector.fires (run (row p s h b) t) ↔
      t=deadline (formula s.pc h) ∧ (accepts p s h ↔ b=true) := by
  rw [input,Barrington.pulse,Bool.eq_iff_iff,Reach.correct];rfl

theorem bounded (p : Table m) (s : State m) (h : Nat) :
    detector.eventually (row p s h true) ↔ accepts p s h := by
  rw [input,eventually,Reach.correct];rfl

theorem complement (p : Table m) (s : State m) (h : Nat) :
    detector.eventually (row p s h false) ↔ ¬accepts p s h := by
  simp only [Detector.eventually,pulse,exists_eq_left,Bool.false_eq_true,iff_false]

theorem one_cell (p : Table m) (s : State m) (h : Nat) (i : Int) :
    row p s h true i≠row p s h false i ↔ i=query (formula s.pc h) := by
  rw [input,input,switch]

theorem query_bit (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    row p s h b (query (formula s.pc h))=b := by rw [input,leading]

theorem family (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, detector.eventually (row p s h true) := by
  constructor
  · rintro ⟨n,a⟩
    exact ⟨n,(bounded _ _ _).mpr ⟨n,by omega,a⟩⟩
  rintro ⟨n,a⟩
  obtain ⟨t,_,z⟩ := (bounded _ _ _).mp a
  exact ⟨t,z⟩

def budget (m h : Nat) := 13*4^Reach.rankBound m h

theorem length_bound (q : Label m) (h : Nat) : count (formula q h)+2≤budget m h :=
  Nat.le_trans (fast _).2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < (4:Nat)) (Reach.rank_size q h)))

theorem resources (p : Table m) (q : Label m) (h : Nat) (b : Bool) (w : List Bool) :
    let n := span (formula q h)
    (encoder p q h b).start w= -66*↑n ∧
    ((encoder p q h b).data w).length=72*n+8 ∧
    deadline (formula q h)=13*n+4 ∧ n≤2049*(3*budget m h+100) := by
  obtain ⟨u,v⟩ := geometry (formula q h) (values p) b w
  have a := length_bound q h
  refine ⟨u,v,rfl,?_⟩
  unfold span Feedback.Five.turns Feedback.Five.delay
  unfold Feedback.Five.turns
  omega

end Rule30.Two.Barrington.Machine
