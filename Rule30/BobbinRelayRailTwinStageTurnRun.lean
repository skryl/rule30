import Rule30.BobbinRelayRailTwinStageTurnStart
import Rule30.BobbinRelayRailTwinStageTurnNextLow
import Rule30.BobbinRelayRailTwinStageTurnNextHigh
import Rule30.BobbinRelayRailTwinStageTurnRear

/-!
A fixed pair of one-cell inputs controls two unbounded, independently
chosen repetition counts. The k first records use b while preserving a.
After a single transfer, all subsequent records use a and preserve the
accumulated effect of b. There is no transition back to the first mode.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000

def supply (j : Nat) (s : Tape) := copies 3493 after j s
def stock := periodic 3493 after
def source (a b : Bool) (k : Nat) := initial a b k stock

theorem next {x : Tape} {n i j : Nat} {a : Bool} (hn : 2≤n)
    (h : Pair x n (lead a) endMark i j) (w : Window x n 3493 after) :
    Pair x (n+3493) (lead a) endMark (i+speed a) (j+30) := by
  refine ⟨?_,Rear.active h.backward w⟩
  cases a
  · exact NextLow.active hn h.forward w
  · exact NextHigh.active hn h.forward w

theorem execute (a b : Bool) (k j : Nat) (s : Tape) :
    Result (initial a b k (supply j s)) a b k j ∧
    drop (steps (initial a b k (supply j s)) 13) (last k j+1)=s := by
  obtain ⟨h,d⟩ := start a b k (supply j s)
  have e := iterate (k:=j) (s:=s) (w:=after) (l:=3493) (p:=speed a) (q:=30)
    (fun hn p w => next hn p w) (by unfold last;omega) h d
  rw [Result,show last k j+1=last k 0+1+3493*j by unfold last;omega]
  exact e

theorem always (a b : Bool) (k j : Nat) : Result (source a b k) a b k j := by
  have h := (execute a b k j stock).1
  rw [supply,stock,fixed] at h
  exact h

theorem literal (a b : Bool) (k j : Nat) :
    drop (source a b k) (last k j+1)=raw stock := by
  have d := (execute a b k j stock).2
  rw [supply,stock,fixed] at d
  exact suffix (always a b k j) (by unfold back;omega) d

theorem common (a b : Bool) (k : Nat) : Repeats (source a b k) (last k 0+1) 3493 := by
  apply periodic_from
  rw [show last k 0+1+3493=last k 1+1 by unfold last;omega,literal,literal]

theorem twoPins (a b v : Bool) (k : Nat) :
    replace (source a b k) 28 (!v)=source v b k ∧
    replace (source a b k) 11 (!v)=source a v k :=
  ⟨front_change a b v _,rear_change a b v _⟩

theorem contacts (a b : Bool) (k j : Nat) (hk : 0<k) (hj : 0<j) :
    Rule30.run (row (source a b k)) (frontTime k j) (↑(frontTime k j)-↑(last k j))=a ∧
    Rule30.run (row (source a b k)) (backTime k j) (↑(backTime k j)-↑(last k j))=(!b) :=
  ⟨(always a b k j).readFront hj,(always a b k j).readBack hk⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
