import Rule30.QueueDialHarpPair

/-! The same active circuit gives all positive affine copies for k = 11j + 2 and m = 3k + 22N − 6. The receiving pulse recomputes a two-bit gate after either or both edits. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def visit (N j : Nat) := 2*N+3*j
def destination (N j : Nat) := slot (visit N j)
def bias (N : Nat) := 22*N-6

theorem dates {N : Nat} (l : 0<N) (j : Nat) :
    destination N j=3*launch j+bias N ∧ launch (j+1)<destination N j ∧
    (39*destination N j)-(39*launch j+8)=858*(N+j)-86 := by
  unfold destination visit launch bias slot;omega

theorem copied (h : Runs x a b) (N j : Nat) :
    early x (destination N j)=late x (launch j) := by
  rw [destination,incoming h,outgoing h,pick,pick,show visit N j%2=j%2 by unfold visit;omega]

theorem neighbor (h : Runs x a b) (N j : Nat) :
    early x (slot (visit N j+1))=late x (launch (j+1)) := by
  rw [incoming h,outgoing h,pick,pick,show (visit N j+1)%2=(j+1)%2 by unfold visit;omega]

theorem compared (h : Runs x a b) (N j : Nat) :
    late x (destination N j)=(late x (launch j) && !late x (launch (j+1))) := by
  rw [←copied h N j,destination,gate h,neighbor h]

theorem isolated (h : Runs x a b) {N : Nat} (l : 0<N) (j : Nat) :
    reading x j true (destination N j)=(!late x (launch j)) ∧
    reading x j true (destination N (j+1))=late x (launch (j+1)) ∧
    nextPulse x j true (destination N j)=(!late x (launch j) && !late x (launch (j+1))) := by
  have v : j+1<visit N j := by unfold visit;omega
  have p : j%2=visit N j%2 := by unfold visit;omega
  have q : j%2≠visit N (j+1)%2 := by unfold visit;omega
  have r : j%2≠(visit N j+1)%2 := by unfold visit;omega
  rw [destination,destination,recompute h _ _ _ (by omega),exactLane h _ _ _ (by omega),
    exactLane h j (visit N (j+1)) true (by unfold visit;omega),
    exactLane h j (visit N j+1) true (by omega),neighbor h]
  rw [←destination,←destination,copied h,copied h]
  simp only [decide_eq_true p,decide_eq_false q,decide_eq_false r,
    Bool.and_true,Bool.and_false,Bool.xor_false,Bool.xor_true,true_and, and_self]

theorem gates (h : Runs x a b) {N : Nat} (l : 0<N) (j : Nat) (d e : Bool) :
    answer x j d e (destination N j)=(late x (launch j) ^^ d) ∧
    answer x j d e (destination N (j+1))=(late x (launch (j+1)) ^^ e) ∧
    answerPulse x j d e (destination N j)=
      ((late x (launch j) ^^ d) && !(late x (launch (j+1)) ^^ e)) := by
  have v : j+1<visit N j := by unfold visit;omega
  have p : j%2=visit N j%2 := by unfold visit;omega
  have q : j%2≠visit N (j+1)%2 := by unfold visit;omega
  have r : j%2≠(visit N j+1)%2 := by unfold visit;omega
  rw [destination,destination,joint h _ _ _ _ (by omega),independent h _ _ _ _ (by omega),
    independent h j (visit N (j+1)) d e (by unfold visit;omega),
    independent h j (visit N j+1) d e (by omega),neighbor h,if_pos p,if_neg q,if_neg r]
  rw [←destination,←destination,copied h,copied h]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Penta.Dial.Harp
