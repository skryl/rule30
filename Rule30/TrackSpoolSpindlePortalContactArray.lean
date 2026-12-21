import Rule30.TrackSpoolSpindlePortalContactReach

/-!
An independently editable literal array at every second western
site. Position d (starting at zero) is the physical ray −4−2d.
Both choices of selector use the very same array.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

def slot (d : Nat) : Int := Signal.side (d+1)
def lowest (n : Nat) : Int := Signal.head (n+1)
def flag (w : Tape) (z : Int) := decide (z≤ -4 ∧ z%2=0) && w ((-z-4).toNat/2)
def array (v : List Op) (n : Nat) (a : Bool) (w : Tape) : Row := fun z=>
  if z<lowest n then false else raw v a z ^^ flag w z
def fringe (v : List Op) (n : Nat) (w : Tape) : Tape := fun d=>
  array v n false w (pin v-↑d-1)

variable {z : Int} {n d : Nat}

theorem number (d : Nat) : slot d=(-4:Int)-2*↑d := by
  unfold slot Signal.side Signal.head;omega

theorem limit (n : Nat) : lowest n=(-3:Int)-2*↑n := by
  unfold lowest Signal.head;omega

theorem direct (v : List Op) (n : Nat) (a : Bool) (w : Tape) (l : d<n) :
    array v n a w (slot d)=(raw v false (slot d) ^^ w d) := by
  have e := east v
  rw [array,if_neg (by rw [limit,number];omega),common v a false _ (by rw [number];omega),
    flag,number,decide_eq_true (by omega),Bool.true_and]
  congr 2;omega

theorem natural (v : List Op) (n : Nat) (a : Bool) (w : Tape) (l : -3≤z) :
    array v n a w z=raw v a z := by
  rw [array,if_neg (by rw [limit];omega),flag,decide_eq_false (by omega),Bool.false_and,
    Bool.xor_false]

theorem clean (v : List Op) (n : Nat) (a : Bool) (w : Tape) (l : z<lowest n ∨ pin v<z) :
    array v n a w z=false := by
  have q := east v
  rcases l with l|l
  · rw [array,if_pos l]
  rw [natural _ _ _ _ (by omega)]
  have t := exterior v 0 a false z (Or.inr l)
  have f := west 0
  simpa [board,show ¬z<ray 0-1 by omega] using t

theorem shared (v : List Op) (n : Nat) (a : Bool) (w : Tape) :
    assemble v a (fringe v n w)=array v n a w := by
  funext z
  rw [assemble]
  split
  · rename_i h
    rw [fringe,show pin v-↑(pin v-z-1).toNat-1=z by omega]
    simp [array,common v false a z (by omega)]
  rename_i h
  have t := east v
  by_cases d : z=pin v
  · rw [d,natural _ _ _ _ (by omega),literal];simp
  rw [decide_eq_false d,Bool.false_and,clean v n a w (by omega)]

theorem suffix (v : List Op) (n : Nat) (w : Tape) :
    ∃s,body v s=fringe v n w := by
  have q : ∀d,d<19+Restart.span v+0 → fringe v n w d=body v receiver d := by
    intro d l
    rw [fringe,natural _ _ _ _ (by unfold pin Board.cut;omega),raw,supplyTape,
      ←full,assemble,if_pos (by omega),show (pin v-(pin v-↑d-1)-1).toNat=d by omega]
    rfl
  obtain ⟨s,t,_⟩ := OpenLoad.adapter v (m:=0) (s:=receiver) q
  exact ⟨s,t⟩

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
