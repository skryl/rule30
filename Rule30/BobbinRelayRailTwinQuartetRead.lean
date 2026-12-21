import Rule30.BobbinRelayRailTwinQuartetPortPair
import Rule30.BobbinRelayRailTwinQuartetPortSingle
import Rule30.BobbinRelayRailTwinQuartetTable
import Rule30.BobbinRelayRailTwinQuartetStart

/-!
The first exit reads one bit of the label. A second exit isolates B.
Both preserve every complete pulse. A table followed by the first
exit produces an arbitrary predicate of the label. The returned
marker can control another count update or feed a fresh quartet.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
open RingScan Carry Shadow.Control Counter Growth Stage
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem pairOK (j : Label) : pair.Sends 10 (marks j) 0 [Turn.lead (both j)] := by
  cases j
  · exact PairA.verified
  · exact PairB.verified
  · exact PairC.verified
  · exact PairD.verified

theorem singleOK (j : Label) : single.Sends 10 (marks j) 0 [Turn.lead (exceptB j)] := by
  cases j
  · exact SingleA.verified
  · exact SingleB.verified
  · exact SingleC.verified
  · exact SingleD.verified

variable {x s : Tape} {n i : Nat} {j : Label} {v : Bool}

theorem one {m : Nat} (h : Holds x n pulse m [Turn.lead v]) :
    Primed x n pulse m (Turn.lead v) := by
  obtain ⟨a,ha,z⟩ := h
  rwa [List.mem_singleton.mp ha] at z

theorem readPair (h : AtLabel x n i j) (d : drop x n=pair.slot s) :
    Primed (steps x 76) (n+92) pulse (15*i) (Turn.lead (both j)) ∧
    drop (steps x 76) (n+92)=s := by
  obtain ⟨p,t⟩ := Card.transfer (i:=i) (pairOK j) pairClock h d
  exact ⟨one p,t⟩

theorem readSingle (h : AtLabel x n i j) (d : drop x n=single.slot s) :
    Primed (steps x 89) (n+105) pulse (15*i) (Turn.lead (exceptB j)) ∧
    drop (steps x 89) (n+105)=s := by
  obtain ⟨p,t⟩ := Card.transfer (i:=i) (singleOK j) singleClock h d
  exact ⟨one p,t⟩

def route (f : Label → Bool) (j : Label) : Label := if f j then .a else .b
def query (f : Label → Bool) (s : Tape) := load (Table.compile (route f)) (pair.slot s)
def time (f : Label → Bool) := ticks (Table.compile (route f))+76
def space (f : Label → Bool) := span (Table.compile (route f))+92

theorem report (f : Label → Bool) (h : AtLabel x n i j) (d : drop x n=query f s) :
    Primed (steps x (time f)) (n+space f) pulse (15*i) (Turn.lead (f j)) ∧
    drop (steps x (time f)) (n+space f)=s := by
  have p : both (route f j)=f j := by unfold route;cases f j <;> rfl
  obtain ⟨a,b⟩ := Table.physical (route f) h d
  have q := readPair a b
  rw [p,←steps_add,Nat.add_assoc] at q
  exact q

theorem add (f : Label → Bool) (h : AtLabel x n i j)
    (d : drop x n=query f (Restart.room false s)) :
    Primed (steps x (time f+495)) (n+space f+713) pulse (15*(i+(f j).toNat))
      (Turn.lead (f j)) ∧ drop (steps x (time f+495)) (n+space f+713)=s := by
  obtain ⟨a,b⟩ := report f h d
  have q := Restart.charge (by unfold space;omega) a b
  rw [show (false != f j)=f j by cases f j <;> rfl,←steps_add] at q
  exact q

/-- An explicit destructive test. The count is consumed by the branch. -/
theorem branch (f : Label → Bool) (h : AtLabel x n i j)
    (d : drop x n=query f (Restart.pin (enter.slot s))) :
    AtLabel (steps x (time f+48)) (n+space f+11+81) 0 (first (Restart.bit i)) ∧
    drop (steps x (time f+48)) (n+space f+11+81)=s := by
  obtain ⟨a,b⟩ := report f h d
  obtain ⟨p,t⟩ := Restart.release (by unfold space;omega) a b
  rw [steps_add]
  exact start (i:=0) p t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
