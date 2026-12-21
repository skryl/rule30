import Rule30.GridRevisitMajorityTrailSparsePairAccum
import Rule30.GridRevisitMajorityTrailSparseTrial

/-!
The computed OR enters a reusable register receiver after every prefix. One cell at the receiver edge masks the contact inputs from the western program until the OR is computed.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Sparse
open Ruler (frame)
variable {x : Row} {s : Tape} {w : Nat}

def mask (s : Tape) (w : Nat) : Row := fun j=>
  if j= -1 then true
  else if -↑(139+w:Nat)≤j then send hot (Raw.load s) (-2-j).toNat
  else false

def launch (x : Row) : Row := fun j=>frame x 1 (j-1)

theorem flip_low (h : x (-1)=true) : launch x 0= !active (sample x 0) := by
  rw [launch,next,Ruler.origin]
  change (x (-1) ^^ (x 0 || x 1))= !(_)
  rw [h];exact (by decide : ∀a b : Bool,(true ^^ (a || b))= (!(a || b))) _ _

theorem safeguard (h : ∀i : Int,-↑(139+w:Nat)≤i → i<0 → x i=mask s w i) :
    Armed (launch x) s w := by
  let y:=send hot (Raw.load s)
  have hi : x (-1)=true := (h _ (by omega) (by omega)).trans (if_pos rfl)
  have q : ∀j<138+w,x (-2-↑j)=y j := by
    intro j l
    rw [h _ (by omega) (by omega),mask,if_neg (by omega),if_pos (by omega)]
    exact congrArg y (by omega)
  intro j l
  have a : fill hot y j=Raw.load s j := congrFun (Repeat.fillSend _ _) _
  rw [launch,next,Ruler.origin,←a,show (-1:Int)-↑j-1= -2-↑j by omega,q _ l]
  match j with
  | 0 =>
    change (y 0 ^^ (x (-1) || x 0))=_
    rw [hi];rfl
  | 1 =>
    rw [show (-2:Int)-↑(1:Nat)+1= -2-↑(0:Nat) by decide,
      show (-2:Int)-↑(1:Nat)+2= -1 by decide,q 0 (by omega),hi]
    rfl
  | j+2 =>
    rw [show (-2:Int)-↑(j+2:Nat)+1= -2-↑(j+1:Nat) by omega,
      show (-2:Int)-↑(j+2:Nat)+2= -2-↑j by omega,q _ (by omega),q _ (by omega)]
    rfl

def machine (w : Nat) (f : Program) (s : Tape) : Row := source (139+w) f (mask s w)

theorem receive (w : Nat) (f : Program) (s : Tape) (k : Nat) :
    let atContact:=frame (machine w f s) (tick (139+w) k)
    Issued (frame (launch atContact) 85) s w (active (value f k)) := by
  dsimp only
  obtain ⟨r,h⟩:=execute (139+w) f (mask s w) k
  have a:=(safeguard h).deliver
  rw [flip_low ((h _ (by omega) (by omega)).trans (if_pos rfl)),r,Bool.not_not] at a
  exact a

theorem triggered (w : Nat) (f : Data) (s : Tape) (k : Nat) :
    let atContact:=frame (machine w (literals f) s) (tick (139+w) k)
    Issued (frame (launch atContact) 85) s w (any f k) := by
  rw [←(scan _ _).2];exact receive _ _ _ _

end Trail.Sparse

end Rule30.Grid.Revisit.Majority
