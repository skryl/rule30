import Rule30.PentaSpliceLoop
import Rule30.PacketSpatialEncode

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)

def Tape.repeats (z : Tape) (n r : Nat) :=
  0<r ∧ ∀ i, n≤i → z.code (i+r)=z.code i

def Tape.compile (z : Tape) (n r : Nat) (initial : List Bool → Bool) : Encoding :=
  encode (z.begin false) (92*(n+r)) (130*(n+r)) 8 (fun w => z.begin (initial w))

variable {z : Tape} {n r : Nat}

theorem Tape.repeats.same (h : z.repeats n r) : z.store (n+r)=z.store n := by
  have e (k i : Nat) (l : n≤i) : z.build (i+r) k=z.build i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.2 i l,show i+r+1=i+1+r by omega,ih _ (by omega)]
  funext j
  rw [store,store,e _ _ (by omega)]

theorem Tape.repeats.returned (h : z.repeats n r) (d : Bool) (j : Int)
    (l : j≤ -1-↑(92*(n+r):Nat)) :
    right (z.begin d) (65*(n+r)) j=
      right (z.begin d) (65*n) (j+↑(92*r:Nat)) := by
  let i := j+92*(↑(n+r:Nat):Int)
  have a := (z.runAt d (n+r)).base i (by unfold i;omega)
  have b := (z.runAt d n).base i (by unfold i;omega)
  rw [h.same,walk] at a
  rw [walk] at b

  rw [right,right,
    show j+↑(65*(n+r):Nat)=i-27*↑(n+r:Nat) by unfold i;omega,
    show j+↑(92*r:Nat)+↑(65*n:Nat)=i-27*n by unfold i;omega,a,b]

theorem Tape.repeats.determined (h : z.repeats n r) (d : Bool) :
    Determined (z.begin d) (-1-↑(92*(n+r):Nat)) (130*(n+r)) := by
  have l := h.1
  rw [show 130*(n+r)=2*(65*(n+r)) by omega]
  exact determines (d:=92*r) (s:=65*n)
    (by omega) (by omega) (h.returned d)

theorem Tape.repeats.built (h : z.repeats n r) (f : List Bool → Bool) (w : List Bool) :
    (z.compile n r f).row w=z.begin (f w) := by
  apply (h.determined false).encoded (m:=8) (f:=fun u => z.begin (f u))
  · intro j l
    rw [Tape.begin,Tape.begin,if_pos l,if_pos l]
  intro j l
  rw [Tape.begin,if_neg (by omega),if_neg (by omega)]

theorem Tape.budget (z : Tape) (n r : Nat) (f : List Bool → Bool) (w : List Bool) :
    let a := z.compile n r f
    (a.data w).length+a.left.bits.length≤92*(n+r)+8+2^(130*(n+r)) :=
  Diagonal.Packets.Spatial.budget _ _ _ _ _ _

end Rule30.Penta.Splice
