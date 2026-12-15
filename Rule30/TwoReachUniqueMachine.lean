import Rule30.TwoReachUniqueSize
import Rule30.TwoReachUniqueBoard
import Rule30.TwoBarringtonMachine

/-!
Every finite two-counter table, initial state, finite horizon and
alarm polarity on a fixed detector. The only pre-valuation parameters
of the script are the label count, starting label and horizon.
-/
namespace Rule30.Two.Reach.Unique.Machine
open Ray (Label Table State)
open Paths (Atom)
open Barrington (Script)
open Barrington.Machine (values accepts)
open Feedback.Five (detector)
variable {m : Nat}

def pins (q : Label m) (h : Nat) := program q h .a
def encoder (p : Table m) (q : Label m) (h : Nat) (b : Bool) :=
  Board.encoding (pins q h) (values p) b
def row (p : Table m) (s : State m) (h : Nat) (b : Bool) :=
  (encoder p s.pc h b).row (Paths.input s.x s.y)

theorem input (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    row p s h b=Board.install (pins s.pc h) (Paths.read p s.x s.y) b := by
  rw [row,encoder,Board.encoded]
  simp [values,Paths.input,List.count_replicate]

theorem pulse (p : Table m) (s : State m) (h t : Nat) (b : Bool) :
    detector.fires (run (row p s h b) t) ↔
      t=Board.deadline (pins s.pc h) ∧ (accepts p s h ↔ b=true) := by
  rw [input,Board.pulse]
  exact and_congr Iff.rfl (evaluate p s h b)

theorem request (p : Table m) (s : State m) (h : Nat) (i : Int) :
    row p s h true i≠row p s h false i ↔ i=Board.query (pins s.pc h) := by
  rw [input,input,Board.request]

theorem request_bit (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    row p s h b (Board.query (pins s.pc h))=b := by rw [input,Board.leading]

theorem literal (p : Table m) (s : State m) (h : Nat) (b : Bool)
    (u w : Script (Atom m)) (a : Atom m) (e : pins s.pc h=u++.ask a::w) :
    let i := u.length+1
    run (row p s h b) (39*i) (Board.site (pins s.pc h) i)=Paths.read p s.x s.y a := by
  rw [input]
  exact Board.physical _ _ _ u w (.ask a) e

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

def limit (m h : Nat) :=
  let k := Local.rounds h
  400*(m+1)*(36*(m+1))^k*2^(k*(k-1))

theorem pin_bound (q : Label m) (h : Nat) : (pins q h).length≤limit m h :=
  Nat.le_trans (length_bound q h .a) (closed m _)

theorem resources (p : Table m) (q : Label m) (h : Nat) (b : Bool) (w : List Bool) :
    let n := Board.span (pins q h)
    (encoder p q h b).start w= -66*↑n ∧
    ((encoder p q h b).data w).length=72*n+8 ∧
    Board.deadline (pins q h)=13*n+4 ∧ n≤2049*(3*limit m h+109) := by
  obtain ⟨u,v⟩ := Board.geometry (pins q h) (values p) b w
  have a := pin_bound q h
  refine ⟨u,v,rfl,?_⟩
  unfold Board.span Feedback.Five.delay Feedback.Five.turns Board.count
  omega

end Rule30.Two.Reach.Unique.Machine
