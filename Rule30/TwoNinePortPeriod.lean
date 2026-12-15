import Rule30.TwoNinePortRun

/-! A periodic instruction stream gives a finite encoding with common
exteriors and only four literal pins varying between the nine inputs. -/
namespace Rule30.Two.Feedback.Nine.Port
open Recurrent Control Packet Plan.Packed Routing.Op
set_option Elab.async false


open Device (Stream)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)

def xField (w : List Bool) : Trit := if w[1]?.getD false then 2 else if w[0]?.getD false then 1 else 0
def yField (w : List Bool) : Trit := xField (w.drop 2)
def pairBits (x y : Trit) := [decide (x=1),decide (x=2),decide (y=1),decide (y=2)]

theorem fields (x y : Trit) : xField (pairBits x y)=x ∧ yField (pairBits x y)=y :=
  by decide +revert +kernel

def compile (p : Stream) (n r : Nat) : Encoding :=
  let k := clock p (n+r)
  encode (input p 0 0) (19*k) (26*k) 13 (fun w => input p (xField w) (yField w))

variable {p : Stream} {n r : Nat}

theorem back (h : p.Repeats n r) (x y : Trit) (j : Int)
    (l : j≤ -1-↑(19*clock p (n+r):Nat)) :
    right (input p x y) (13*clock p (n+r)) j=
      right (input p x y) (13*clock p n) (j+↑(19*(clock p (n+r)-clock p n):Nat)) := by
  let i := j+19*clock p (n+r)
  have a := (execute p x y (n+r)).base i (by unfold i;omega)
  have b := (execute p x y n).base i (by unfold i;omega)
  have g : clock p n≤clock p (n+r) := by have := p.grows (Nat.le_add_right n r);unfold clock;omega
  rw [h.same,frame] at a
  rw [frame] at b
  rw [right,right,
    show j+↑(13*clock p (n+r):Nat)=i-6*clock p (n+r) by unfold i;omega,
    show j+↑(19*(clock p (n+r)-clock p n):Nat)+↑(13*clock p n:Nat)=
      i-6*clock p n by unfold i;omega,a,b]

theorem fixed (h : p.Repeats n r) (x y : Trit) :
    Determined (input p x y) (-1-↑(19*clock p (n+r):Nat)) (26*clock p (n+r)) := by
  have l := h.1
  have a : clock p n<clock p (n+r) := by have := p.grows (Nat.le_add_right n r);unfold clock;omega
  rw [show 26*clock p (n+r)=2*(13*clock p (n+r)) by omega]
  exact determines (d:=19*(clock p (n+r)-clock p n)) (s:=13*clock p n)
    (by omega) (by omega) (back h x y)

theorem encoded (h : p.Repeats n r) (x y : Trit) :
    (compile p n r).row (pairBits x y)=input p x y := by
  have e (w : List Bool) : (compile p n r).row w=input p (xField w) (yField w) := by
    apply (fixed h 0 0).encoded (m:=13) (f:=fun u => input p (xField u) (yField u))
    · intro j l
      rw [input,input,if_pos l,if_pos l]
    intro j l
    rw [input,if_neg (by omega),if_neg (by omega)]
  rw [e,(fields x y).1,(fields x y).2]

theorem periodic (h : p.Repeats n r) (x y : Trit) (i : Nat) :
    Nine.read (frame ((compile p n r).row (pairBits x y)) (clock p i))=p.state (state x y) i := by
  rw [encoded h]
  exact observe p x y i

end Rule30.Two.Feedback.Nine.Port
