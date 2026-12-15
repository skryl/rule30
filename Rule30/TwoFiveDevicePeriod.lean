import Rule30.TwoFiveDeviceStream
import Rule30.PacketSpatialEncode

/-!
A periodic list of commands yields a computable periodic western
exterior for the entire five-state installation. The live register
can change at every return. Its states never enter the period search.
-/
namespace Rule30.Two.Feedback.Five.Device.Stream
open Recurrent Control
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)

def Repeats (p : Stream) (n r : Nat) :=
  0<r ∧ ∀ i, n≤i → (p.op (i+r)).tape=(p.op i).tape

def compile (p : Stream) (n r : Nat) (initial : List Bool → State) : Encoding :=
  let m := p.clock (n+r)
  encode (p.input 0) (19*m) (26*m) 8 (fun w => p.input (initial w))

variable {p : Stream} {n r : Nat}

theorem Repeats.same (h : p.Repeats n r) : p.tape (n+r)=p.tape n := by
  have e (k i : Nat) (l : n≤i) : p.build (i+r) k=p.build i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.2 i l,show i+r+1=i+1+r by omega,ih _ (by omega)]
  funext j
  rw [tape,tape,e _ _ (by omega)]

theorem Repeats.returned (h : p.Repeats n r) (s : State) (j : Int)
    (l : j≤ -1-↑(19*p.clock (n+r):Nat)) :
    right (p.input s) (13*p.clock (n+r)) j=
      right (p.input s) (13*p.clock n) (j+↑(19*(p.clock (n+r)-p.clock n):Nat)) := by
  let i := j+19*p.clock (n+r)
  have a := (p.execute s (n+r)).base i (by unfold i;omega)
  have b := (p.execute s n).base i (by unfold i;omega)
  have g := p.grows (Nat.le_add_right n r)
  rw [h.same,frame] at a
  rw [frame] at b
  rw [right,right,
    show j+↑(13*p.clock (n+r):Nat)=i-6*p.clock (n+r) by unfold i;omega,
    show j+↑(19*(p.clock (n+r)-p.clock n):Nat)+↑(13*p.clock n:Nat)=
      i-6*p.clock n by unfold i;omega,a,b]

theorem Repeats.determined (h : p.Repeats n r) (s : State) :
    Determined (p.input s) (-1-↑(19*p.clock (n+r):Nat)) (26*p.clock (n+r)) := by
  have l := h.1
  have a := p.grows (Nat.le_add_right n r)
  rw [show 26*p.clock (n+r)=2*(13*p.clock (n+r)) by omega]
  exact determines (d:=19*(p.clock (n+r)-p.clock n)) (s:=13*p.clock n)
    (by omega) (by omega) (h.returned s)

theorem Repeats.built (h : p.Repeats n r) (initial : List Bool → State) (w : List Bool) :
    (p.compile n r initial).row w=p.input (initial w) := by
  apply (h.determined 0).encoded (m:=8) (f:=fun u => p.input (initial u))
  · intro j l
    rw [input,input,if_pos l,if_pos l]
  intro j l
  rw [input,if_neg (by omega),if_neg (by omega)]

theorem budget (p : Stream) (n r : Nat) (initial : List Bool → State) (w : List Bool) :
    let a := p.compile n r initial
    let m := p.clock (n+r)
    (a.data w).length+a.left.bits.length≤19*m+8+2^(26*m) :=
  Diagonal.Packets.Spatial.budget _ _ _ _ _ _

theorem Repeats.run (h : p.Repeats n r) (initial : List Bool → State) (w : List Bool) (i : Nat) :
    (p.op i).Live (frame ((p.compile n r initial).row w) (p.clock i))
      (p.tape (i+1)) (p.state (initial w) i) := by
  rw [h.built]
  exact (p.execute _ _).live

end Rule30.Two.Feedback.Five.Device.Stream
