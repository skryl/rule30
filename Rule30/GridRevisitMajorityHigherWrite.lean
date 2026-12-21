import Rule30.GridRevisitMajorityHigherOperand

/-!
A bit carried by the terminal mark writes through the phase memory. The high digit selected by the dyadic spacing gates its effect on an independent adjacent operand.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever
open Field.Crystal

variable {x s : Tape} {n k j a : Nat} {b h d v : Bool}

def epoch (k a : Nat) := 48*power k a+104
def ray (n j : Nat) := n+13+j

structure Contact (x : Tape) (n j : Nat) (b h d : Bool) : Prop where
  edge : x (n+11)=false
  mark : x (n+12)=(!b)
  clear : ∀ l<j, x (ray n l)=false
  high : x (ray n j)=h
  data : x (ray n j+1)=d

def writes (j : Nat) (b h d : Bool) := action j (!b) h d

def Result (x : Tape) (n j : Nat) (b h d : Bool) :=
  steps x (tick j) (ray n j)=(h ^^ !b) ∧
  steps x (tick (j+1)) (ray n j+1)=writes j b h d

theorem Contact.run (p : Contact x n j b h d) : Result x n j b h d := by
  have e : Corridor x (n+11) j (!b) := by
    refine ⟨p.mark,?_,p.clear⟩
    rw [p.edge,p.mark,Bool.or_false]
  have r := cross e
  dsimp only at r
  rw [show n+11+2+j=ray n j from rfl,p.high,p.data] at r
  exact r

theorem Contact.marker (p : Contact x n j b h d) (v : Bool) :
    Contact (RingScan.replace x (n+12) (!v)) n j v h d := by
  constructor
  · simpa [RingScan.replace] using p.edge
  · simp [RingScan.replace]
  · intro l hl
    rw [RingScan.replace,if_neg (by unfold ray;omega),p.clear _ hl]
  · rw [RingScan.replace,if_neg (by unfold ray;omega),p.high]
  rw [RingScan.replace,if_neg (by unfold ray;omega),p.data]

theorem Contact.digit (p : Contact x n j b h d) (v : Bool) :
    Contact (RingScan.replace x (ray n j) v) n j b v d := by
  constructor
  · rw [RingScan.replace,if_neg (by unfold ray;omega),p.edge]
  · rw [RingScan.replace,if_neg (by unfold ray;omega),p.mark]
  · intro l hl
    rw [RingScan.replace,if_neg (by unfold ray;omega),p.clear _ hl]
  · simp [RingScan.replace]
  rw [RingScan.replace,if_neg (by omega),p.data]

/-- Flipping just the generated mark changes the neighboring write exactly
when the selected higher digit is low. -/
theorem Contact.gated (p : Contact x n j b h d) :
    steps (RingScan.replace x (n+12) b) (tick (j+1)) (ray n j+1) ≠
      steps x (tick (j+1)) (ray n j+1) ↔ h=false := by
  have r := (p.marker (!b)).run.2
  rw [Bool.not_not] at r
  rw [r,p.run.2]
  unfold writes action
  cases b <;> cases h <;> cases d <;> cases odd ((j+1)/2) <;> decide

/-- The second direction uses the same cells. A single edit of the
high digit changes the write exactly at one polarity of the marker. -/
theorem Contact.steer (p : Contact x n j b h d) :
    steps (RingScan.replace x (ray n j) (!h)) (tick (j+1)) (ray n j+1) ≠
      steps x (tick (j+1)) (ray n j+1) ↔ (!b)=odd ((j+1)/2) := by
  rw [(p.digit (!h)).run.2,p.run.2]
  unfold writes action
  cases b <;> cases h <;> cases d <;> cases odd ((j+1)/2) <;> decide

theorem openRun (hn : 2≤n) (u : live x n (power k a) b)
    (p : drop x n=load s) (e : Blank s k) :
    Contact (steps x (epoch k a)) n (index k) b (odd a)
      (stored k a (s (index k+1))) := by
  obtain ⟨g,r⟩ := contact hn u p
  have t := transfer hn u p
  obtain ⟨l,m,z⟩ := digits e a
  rw [←t] at l m z
  refine ⟨g,r,l,m,?_⟩
  unfold ray epoch
  rw [Nat.add_assoc (n+13) (index k) 1]
  exact z

theorem operate (hn : 2≤n) (u : live x n (power k a) b)
    (p : drop x n=load (register k v s)) :
    Contact (steps x (epoch k a)) n (index k) b (odd a) (stored k a v) := by
  have h := openRun hn u p (set k v s).1
  rwa [(set k v s).2.1] at h

theorem independent (k a : Nat) (b : Bool) :
    writes (index k) b (odd a) (stored k a true) =
      (!writes (index k) b (odd a) (stored k a false)) := by
  unfold writes action stored
  cases b <;> cases odd a <;> cases correction k a <;> cases odd ((index k+1)/2) <;> decide

end Higher.Lever

end Rule30.Grid.Revisit.Majority
