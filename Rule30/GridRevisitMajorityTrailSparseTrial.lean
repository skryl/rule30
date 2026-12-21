import Rule30.GridRevisitMajorityTrailSparseAdapter
import Rule30.GridRevisitMajorityTrailSparseEdit

/-!
Each later handoff is inverted by flipping one computed contact. No intervention changes the loaded operands or the receiver.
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

theorem arms (s : Tape) (h : ∀i : Int,-↑(138+w:Nat)≤i → i<0 → x i=stock s w i) :
    Armed x s w := by
  intro j l
  rw [h _ (by omega) (by omega),stock,if_pos (by omega)]
  exact congrArg _ (by omega)

theorem changed (w : Nat) (f : Data) (s : Tape) (k n : Nat) (l : k≤n) :
    let q:=clock (138+w)
    let y:=intervene (receiver w f s) (date q k)
    Issued (frame y (date q n-date q k+85)) s w (parity f n) := by
  dsimp only
  obtain ⟨a,b⟩:=ongoing (138+w) f (stock s w) k n l
  have r := (arms s b).deliver
  rw [a,Bool.not_not] at r
  rw [Ruler.add]
  exact r

theorem independent (w : Nat) (f : Data) (s : Tape) (k : Nat) (a : Bool) (j : Int) :
    receiver w (fun i=>if i=k then a else f i) s j =
      if j=pin (clock (138+w)) k then a else receiver w f s j := by
  have e:=nonnegative (clock (138+w)) k
  rw [receiver,receiver,wire,wire,flip]
  by_cases l : j<0
  · rw [if_pos l,if_neg (by omega),if_pos l]
  rw [if_neg l,if_neg l]

end Trail.Sparse

end Rule30.Grid.Revisit.Majority
