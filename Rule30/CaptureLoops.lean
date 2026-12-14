import Rule30.CaptureWide

/-!
A capture can be delayed through complete passes over every tuple.
The live registers are still cycling when the stationary alarm rings.
-/
namespace Rule30.Capture
open Ruler Ruler.Tapped.Flow
open TritLatch (pulse)

namespace Wide.Job
variable (z : Job)

def extend (cycles : Nat) : Job :=
  { z with count := z.count+2^(z.width+1)*cycles }

theorem same_source (cycles : Nat) : (z.extend cycles).stream=z.stream := rfl

theorem same_test (cycles : Nat) (m : Nat) :
    (z.extend cycles).tuple m=z.tuple m := by
  rw [generated_word,generated_word]
  rfl

theorem cycle (m : Nat) : z.parity (m+2^z.width)= !z.parity m := by
  rw [←z.accumulation,←z.accumulation,←Nat.add_assoc,z.all_states]

theorem pause (cycles : Nat) :
    (z.extend cycles).parity (z.extend cycles).count=z.parity z.count := by
  have q : Digital z.raw := changing _ _
  rw [←accumulation,←accumulation,value,value]
  change z.raw (z.start+(z.lag+(z.count+2^(z.width+1)*cycles))) z.width=_
  rw [←Nat.add_assoc,←Nat.add_assoc,q.stable (Nat.lt_succ_self _),Nat.add_assoc]

theorem later (cycles t : Nat) :
    let y := z.extend cycles
    pulse.fires (run y.row t) ↔
      y.reports≤t ∧ (t-y.reports)%17=0 ∧ z.parity z.count=true := by
  dsimp only
  rw [capture,z.pause]

theorem length (cycles : Nat) :
    (z.extend cycles).reports=z.reports+
      865*(Scan.interval z.prefixSize*(2^(z.width+1)*cycles)) := by
  have a : (z.extend cycles).cutoff =
      z.cutoff+Scan.interval z.prefixSize*(2^(z.width+1)*cycles) := by
    simp [extend,cutoff,Nat.mul_add,Nat.add_assoc]
  rw [reports,reports,a]
  unfold time Runway.time Runway.distance
  simp only [Bool.not_true,Bool.false_eq_true,if_false]
  omega

end Wide.Job

namespace Scan.Query
variable (z : Query)

theorem operations (h : z.mode=true) (m : Nat) :
    z.read m 0=(issue (z.reading m) z.width).active ∧
    z.read m 1=(issue (z.reading m) z.width).delayed := by
  unfold read digits
  rw [h,if_pos rfl,if_pos rfl,Nat.add_zero,act,wait_bit]
  exact ⟨rfl,rfl⟩

theorem stored_pair (h : z.mode=false) (m : Nat) :
    z.read m 0=z.reading m (address z.width) ∧ z.read m 1=z.reading m (other z.width) := by
  rw [read,read,digits,digits,h]
  exact ⟨rfl,rfl⟩

theorem executing (m : Nat) :
    ∀ j≤z.width, issue (z.reading m) j=issue (round (phase z.k) z.width (z.start+m)) j ∧
      arrival (z.reading m) j=arrival (round (phase z.k) z.width (z.start+m)) j :=
  fun j h => (shared (z.live m) j h).symm

def defer (cycles : Nat) := {z with loops:=z.loops+cycles}

theorem repeat_input (cycles : Nat) : (z.defer cycles).stream=z.stream := rfl

theorem later (cycles : Nat) : (z.defer cycles).reports =
    z.reports+865*(interval z.width*(8*cycles)) := by
  have p : (z.defer cycles).horizon=z.horizon+interval z.width*(8*cycles) := by
    simp [defer,horizon,Nat.mul_add,Nat.add_assoc];rfl
  rw [reports,reports,p]
  unfold time Runway.time Runway.distance
  simp only [Bool.not_true,Bool.false_eq_true,if_false]
  omega

theorem same_answer (cycles : Nat) :
    pulse.eventually (z.defer cycles).row ↔ pulse.eventually z.row := by
  rw [row,row,eventual,eventual,held,held,value,value]
  rfl

end Scan.Query

namespace Fast

def empty : Period := ⟨[false],by decide⟩
def Test.format (q : Test) : Job := ⟨q.stream,q.cutoff,true,5⟩
def encoding (plan : List Bool → Test) := Job.encoding empty (fun w => (plan w).format)

theorem encoded (plan : List Bool → Test) (w : List Bool) :
    (encoding plan).row w=(plan w).row := by
  apply Job.encoded
  intro i
  change frame seed (plan w).start (↑(5+i:Nat))=empty.read i
  rw [stable _ _ (by omega),seed,decide_eq_false (by omega)]
  simp [empty,Period.read,Nat.mod_one]

end Fast
end Rule30.Capture
