import Rule30.TrackSpoolSpindlePortalContactLoad
import Rule30.TrackSpoolSpindlePortalContactReread

/-!
Changing a storage pin does not leak the selector through the
preparatory history. Both scripts run with exactly the same altered
continuation. At release their entire register regions coincide.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {x y : Row} {k : Nat} {a : Bool} {v : List Op}

def assemble (v : List Op) (a : Bool) (t : Tape) : Row := fun z=>
  if z<pin v then t (pin v-z-1).toNat else decide (z=pin v) && a

def body (v : List Op) (s : Tape) := Renew.adapter .keep (Restart.load v s)
def part (v : List Op) (i : Nat) (b : Bool) : Tape := fun n=>
  board v i false b (pin v-↑n-1)

theorem full (v : List Op) (a : Bool) (t : Tape) :
    assemble v a t=place (Rec.concat (fun i=>decide (i=2) && a) 3 t) (Board.cut v) := by
  funext z
  rw [assemble,place,RingScan.row]
  unfold pin
  by_cases e : z<↑(Board.cut v)-3
  · rw [if_pos e,if_neg (by omega),Rec.concat,if_neg (by omega)]
    congr 1;omega
  rw [if_neg e]
  split
  · simp [show z≠↑(Board.cut v)-3 by omega]
  rw [Rec.concat,if_pos (by omega)]
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

theorem current (v : List Op) (i : Nat) (a b : Bool) :
    assemble v a (part v i b)=board v i a b := by
  funext z
  rw [assemble]
  split
  · rename_i h
    rw [part,show pin v-↑(pin v-z-1).toNat-1=z by omega]
    simp [board,common v false a z (by omega)]
  rename_i h
  by_cases d : z=pin v
  · rw [d,(inputs v i a b a b).1];simp
  rw [decide_eq_false d,Bool.false_and,exterior v i a b z (by omega)]

theorem alternate (v : List Op) (i : Nat) (b : Bool) :
    ∃s,body v s=part v i b := by
  have q : ∀n,n<19+Restart.span v+0 → part v i b n=body v receiver n := by
    intro n l
    let z := pin v-↑n-1
    have h : 0≤z := by unfold z pin Board.cut;omega
    have p := west i
    have d : part v i b n=raw v false z := by
      change board v i false b z=_
      simp [board,show ¬z<ray i-1 by omega,show z≠ray i by omega]
    rw [d,raw,supplyTape,←full,assemble,if_pos (by unfold z;omega),
      show (pin v-z-1).toNat=n by unfold z;omega]
    rfl
  obtain ⟨s,t,_⟩ := OpenLoad.adapter v (m:=0) (s:=receiver) q
  exact ⟨s,t⟩

theorem release (h : Restart.Valid v (0,a)) (s : Tape) :
    let y := Ruler.frame (assemble v a (body v s)) (Restart.delay v)
    Driven y (Board.count v a) ∧ ∀z,z<0 → y z=s (-z-1).toNat := by
  let u := Rec.concat (fun i=>decide (i=2) && a) 3 (body v s)
  have e : drop u (2+1)=Renew.adapter .keep (Restart.load v s) := Rec.tail ..
  obtain ⟨g,d⟩ := Renew.release (by decide) e
  rw [show u 2=a by simp [u,Rec.concat]] at g
  obtain ⟨l,p,t⟩ := Restart.execute ⟨by decide,g,d⟩ h
  dsimp only
  rw [full,placed,Restart.delay,steps_add]
  refine ⟨source p l,?_⟩
  intro z h
  rw [place,show z+1-↑(Board.cut v)= -↑(22+Restart.span v+(-z-1).toNat:Nat) by
    unfold Board.cut;omega,Cadence.tape]
  exact congrFun t _

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
