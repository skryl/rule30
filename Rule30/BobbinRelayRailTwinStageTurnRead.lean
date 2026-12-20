import Rule30.BobbinRelayRailTwinStageRun
import Rule30.BobbinRelayRailTwinStageTurn

/-!
Two-stage counts and ordinary Rule 30 observation dates. Both probes have
schedules independent of a and b. Only the forward probe is linear in
the number of records.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

def speed (a : Bool) := 159+a.toNat
def front (a : Bool) (k j : Nat) := 132*k+57+speed a*j
def back (b : Bool) (k j : Nat) := rate b*k+10+30*j
def last (k j : Nat) := Stage.ray k+1254+3493*j
def frontTime (k j : Nat) := 13+15*front false k j
def backTime (k j : Nat) := 13+date (last k j+1) (15*back false k j+1)

def Result (x : Tape) (a b : Bool) (k j : Nat) :=
  Pair (steps x 13) (last k j+1) (lead a) endMark (front a k j) (back b k j)

variable {x : Tape} {n i j k : Nat} {a b : Bool}

theorem trim (h : At x n (train pulse endMark i)) : At x n (Short.line i) := by
  induction i generalizing x with
  | zero => exact (At.take (a:=Short.mark) (b:=endMark.drop 14) h).1
  | succ i ih =>
    obtain ⟨u,t⟩ := At.take (a:=pulse) (b:=train pulse endMark i) h
    exact u.extend (ih t)

theorem Result.ahead (h : Result x a b k j) :
    Ahead (steps x 13) (last k j+1) (front a k j) := by
  have f := h.forward
  have e : past pulse (15*front a k j)=train pulse [] (front a k j) := by
    unfold past part
    rw [show 15*front a k j%15=0 by omega,show 15*front a k j/15=front a k j by omega];rfl
  refine ⟨f.train.trans e,?_⟩
  cases a <;> exact (future_cons.mp f.mark).1

theorem Result.counts (h : Result x a b k j) :
    Ahead (steps x 13) (last k j+1) (front a k j) ∧
    At (steps x 13) (last k j+1) (Short.line (back b k j)) :=
  ⟨h.ahead,trim h.backward⟩

theorem Result.readFront (h : Result x a b k j) (l : 0<j) :
    Rule30.run (row x) (frontTime k j) (↑(frontTime k j)-↑(last k j))=a := by
  have e := forward_sample (r:=front false k j) h.ahead
    (by cases a <;> simp [front,speed] <;> omega)
  have v : (front false k j != front a k j)=a := by
    cases a
    · exact bne_self_eq_false _
    · exact bne_iff_ne.mpr (by simp [front,speed];omega)
  rw [v,run_eq,←steps_add,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,frontTime] using e

theorem Result.readBack (h : Result x a b k j) (l : 0<k) :
    Rule30.run (row x) (backTime k j) (↑(backTime k j)-↑(last k j))=(!b) := by
  have le : back false k j ≤ back b k j := by cases b <;> simp [back,rate] <;> omega
  have v : (back false k j == back b k j)=(!b) := by
    cases b
    · exact beq_self_eq_true _
    · exact beq_eq_false_iff_ne.mpr (by simp [back,rate];omega)
  have e : atTime (steps x 13) (date (last k j+1) (15*back false k j+1)) (last k j)=(!b) := by
    rw [observe _ _ _ _ (by simp [back,rate,last,Stage.ray];omega) (by omega),
      rear_sample h.counts.2 le]
    exact v
  rw [run_eq,←steps_add,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,backTime] using e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
