import Rule30.TwoReachLocal
import Rule30.TwoBarringtonMachine

/-!
The local formula on the same fixed all-tick detector as the original
bounded compiler. The request bit chooses either polarity, each table
or threshold query is readable when its command starts, and the rank
budget depends only on the number of labels and the horizon.
-/
namespace Rule30.Two.Reach.Local.Machine
open Ray (Label Table State)
open Feedback.Five (detector)
open Barrington (Script span encoding deadline query source wire)
open Barrington.Machine (values accepts)
open Paths (Atom)

variable {m : Nat}

def encoder (p : Table m) (q : Label m) (h : Nat) (b : Bool) :=
  encoding (Local.formula q h) (values p) b

def row (p : Table m) (s : State m) (h : Nat) (b : Bool) :=
  (encoder p s.pc h b).row (Paths.input s.x s.y)

theorem input (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    row p s h b=Barrington.install (Local.formula s.pc h) (Paths.read p s.x s.y) b := by
  rw [row,encoder,Barrington.encoded]
  simp [values,Paths.input,List.count_replicate]

theorem pulse (p : Table m) (s : State m) (h t : Nat) (b : Bool) :
    detector.fires (run (row p s h b) t) ↔
      t=deadline (Local.formula s.pc h) ∧ (accepts p s h ↔ b=true) := by
  rw [input,Barrington.pulse,Bool.eq_iff_iff,Local.correct];rfl

theorem request (p : Table m) (s : State m) (h : Nat) (i : Int) :
    row p s h true i≠row p s h false i ↔ i=query (Local.formula s.pc h) := by
  rw [input,input,Barrington.switch]

theorem literal (p : Table m) (s : State m) (h : Nat) (b : Bool)
    (u w : Script (Atom m)) (a : Atom m) (e : source (Local.formula s.pc h)=u++.ask a::w) :
    let i := u.length+1
    run (row p s h b) (39*i) (wire (Local.formula s.pc h) i)=Paths.read p s.x s.y a := by
  rw [input]
  exact Barrington.physical _ _ _ u w (.ask a) e

theorem bounded (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    detector.eventually (row p s h b) ↔ (accepts p s h ↔ b=true) := by
  simp only [Detector.eventually,pulse,exists_eq_left]

theorem family (p : Table m) (s : State m) :
    Halts (step p) (stopped p) s ↔ ∃ h, detector.eventually (row p s h true) := by
  simp only [bounded,iff_true]
  constructor
  · rintro ⟨n,a⟩
    exact ⟨n,n,by omega,a⟩
  rintro ⟨_,t,_,a⟩
  exact ⟨t,a⟩

def budget (m h : Nat) := 13*4^Local.rankBound m h

theorem length_bound (q : Label m) (h : Nat) : Barrington.count (Local.formula q h)+2≤budget m h :=
  Nat.le_trans (Barrington.fast _).2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < (4:Nat)) (Local.rank_size q h)))

theorem resources (p : Table m) (q : Label m) (h : Nat) (b : Bool) (w : List Bool) :
    let n := span (Local.formula q h)
    (encoder p q h b).start w= -66*↑n ∧
    ((encoder p q h b).data w).length=72*n+8 ∧
    deadline (Local.formula q h)=13*n+4 ∧ n≤2049*(3*budget m h+100) := by
  obtain ⟨u,v⟩ := Barrington.geometry (Local.formula q h) (values p) b w
  have a := length_bound q h
  refine ⟨u,v,rfl,?_⟩
  unfold span Feedback.Five.turns Feedback.Five.delay
  unfold Feedback.Five.turns
  omega

end Rule30.Two.Reach.Local.Machine
