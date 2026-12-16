import Rule30.MarchTapUnary
import Rule30.MarchTapCode

namespace Rule30.MovingReel.March.Tap
open Sand (Difference)
open Log (Tape Diff)
open Toggle (Plan Ready skip frame edge)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {x y z : Row} {a b d e : Bool} {u : Duo.Instruction} {i j k n : Nat}
variable {p : Plan} {h g : Tape} {r s : Int}

/-! One physical veto, the following parity bit and a separate cell
for the corresponding archive entry are present simultaneously. -/

def changed (p : Plan) (a b : Bool) (i : Nat) : Tape :=
  flip (raw (Toggle.boot p a b) p) i

theorem sole (s : unary p) (a b : Bool) (i k : Nat) :
    let h := changed p a b i
    let z := drive (Toggle.boot p a b) p h k
    (h k≠ask z (p k) (-1) ↔ k=i) := by
  dsimp only
  rw [generated s]
  by_cases e : k=i <;> simp [changed,flip,e]

theorem signal (s : unary p) (a b : Bool) (l : i<k) :
    let z := Toggle.boot p a b
    let x := frame z p k
    let y := drive z p (changed p a b i) k
    Fifo.lane y 1=Fifo.lane x 1 ∧ Fifo.lane y 2=(!Fifo.lane x 2) ∧
      Difference x y (address p k i) := by
  dsimp only
  rw [←natural]
  let h := raw (Toggle.boot p a b) p
  have w := (ready p a b h k).read
  have u := (ready p a b (changed p a b i) k).read
  refine ⟨u.1.trans ((unchanged s a b _ k).trans
    ((unchanged s a b h k).symm.trans w.1.symm)),?_,lasting _ p (flipped h i) l⟩
  rw [u.2,w.2,changed,once,if_pos l]

def visit (slots width j i : Nat) := slots+(3+width)*j+i

theorem affine (s : unary p) (a b : Bool) (slots width j i : Nat) (l : 0<slots) :
    let k := visit slots width j i
    let z := Toggle.boot p a b
    let y := drive z p (changed p a b j) k
    run y 52 (-14)=(!run z (Toggle.elapsed p k+52) (-(Toggle.shift p k:Int)-14)) ∧
    y (address p k j)≠frame z p k (address p k j) := by
  have v := signal s a b (i:=j) (k:=visit slots width j i)
    (by unfold visit;rw [Nat.add_mul];omega)
  refine ⟨?_,Ne.symm v.2.2.1⟩
  dsimp only
  have e := v.2.1
  rw [Fifo.lane,Fifo.lane,frame,view_run,view,←run_add] at e
  exact e

end Rule30.MovingReel.March.Tap
