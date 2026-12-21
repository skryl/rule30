import Rule30.TrackSpoolSpindlePortalContactMask

/-!
An infinite strip extension of the finite array. At each fixed
address the equality with a sufficiently long finite crop holds for
all ticks. An input may therefore be loaded past any fixed capacity
without changing the launch preparation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact.Line
open Grid.Revisit.ClockRail.Machine
variable {a : Bool} {w : Tape} {d n : Nat}

def board (a : Bool) (w : Tape) : Row := fun z=>raw first a z ^^ flag w z
def begin := Restart.delay first
def mark (x : Row) (t : Nat) := Rule30.run x t (2*↑begin-↑t)

theorem budget : begin=994 ∧ Contact.pin first=1456 := by decide +kernel

theorem equal (a : Bool) (w : Tape) (t : Nat) :
    ∀z,lowest n≤z → Ruler.frame (board a w) t z=Ruler.frame (array first n a w) t z := by
  apply Ruler.same
  intro z l
  rw [board,array,if_neg (by omega)]

theorem sample (a : Bool) (w : Tape) (l : d<n) :
    mark (board a w) (begin+(d+2))=testCell first 0 n a w d := by
  have h := equal (n:=n) a w (begin+(d+2)) (slot d) (by rw [limit,number];omega)
  rw [Ruler.frame,Ruler.frame,number] at h
  rw [mark,testCell,Nat.mul_zero,Nat.add_zero]
  rw [show (2:Int)*↑begin-↑(begin+(d+2):Nat)= -4-2*↑d+↑(begin+(d+2):Nat) by omega,h]
  unfold begin
  congr 1;omega

theorem read (a : Bool) (p : Zero w d) :
    mark (board a w) (begin+(d+2))=w d := by
  rw [sample a w (by omega : d<d+1),(start (d+1)).cell a (by omega) p]

theorem send (a : Bool) (w : Tape) :
    Ruler.frame (board a w) (begin+1) (-1)=(!a) := by
  rw [equal (n:=0) _ _ _ _ (by rw [limit];omega)]
  have u := (start 0).send a w
  rw [Signal.emitted,armed,Nat.mul_zero,Nat.add_zero,←Ruler.add] at u
  exact u

theorem endpoint (a : Bool) (w : Tape) (d : Nat) :
    Rule30.run (board a w) (begin+(d+2)) (↑begin-1-↑d)=outgoing first 0 (d+1) a w d := by
  have u := equal (n:=d+1) a w (begin+(d+2)) (Signal.head (d+1)) (by
    rw [limit];unfold Signal.head;omega)
  rw [Ruler.frame,Ruler.frame,Signal.head] at u
  rw [outgoing,Nat.mul_zero,Nat.add_zero]
  rw [show (↑begin:Int)-1-↑d= -2*↑(d+1:Nat)-1+↑(begin+(d+2):Nat) by omega,u]
  unfold begin
  congr 1;omega

theorem route (w : Tape) (d : Nat) :
    let out := fun a=>Rule30.run (board a w) (begin+(d+2)) (↑begin-1-↑d)
    out false≠out true ↔ Zero w d := by
  dsimp only
  rw [endpoint,endpoint]
  exact (start _).route _ (by omega)

end Contact.Line

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
