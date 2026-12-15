import Rule30.DoubleTapePentRadixFifoRead
import Rule30.DoubleTapePentWatchRepeat

/-!
Return the pair to the stationary interface. For the two-bit
appendant 01 the operation simply swaps the two written pins,
so it can rotate any two independently supplied digits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
open Two.Feedback Control Routing.Op
open Five.Guarded (after_after)
set_option Elab.async false

inductive Block where
  | empty | zero | one | both
  deriving DecidableEq, Repr

namespace Block

def bits : Block → List Bool
  | .empty => []
  | .zero => [false]
  | .one => [true]
  | .both => [false,true]

def phase : Block → State
  | .empty => 0
  | .zero => 1
  | .one => 4
  | .both => 2

def step (r : Block) : Block → Block
  | .empty => .empty
  | .zero => .empty
  | .one => r
  | .both => .one

theorem active (q : Block) : q.phase=0 ↔ q.bits=[] := by cases q <;> decide

theorem digits (q : Block) :
    pins q.phase=(q.bits.headD false,q.bits.tail.headD false) := by cases q <;> rfl

end Block

open Five.Device (key seq)

def route : Block → Five.Device
  | .empty => (key 6).seq ((key 7).seq (Five.Latch.Once.rotate.seq (key 0)))
  | .zero => (key 6).seq (Five.Latch.Once.rotate.seq ((key 5).seq (key 2)))
  | .one => (key 6).seq ((key 8).seq (Five.Latch.Once.rotate.seq (key 5)))
  | .both => (key 3).seq ((key 8).seq ((key 8).seq Five.Latch.Once.rotate))

def dest (r : Block) (b : Bits) := decode ((route r).action (result b))
def loop (r : Block) : Loop := ⟨device.seq (route r)⟩

theorem width (r : Block) : (route r).cost=7 := by cases r <;> rfl
theorem cost (r : Block) : (loop r).device.cost=10 := by cases r <;> rfl
theorem margin (r : Block) : (loop r).drift=464 := by rw [Loop.drift,cost]
theorem period (r : Block) : (loop r).period=6566 := by rw [Loop.period,cost]

theorem dispatch (r : Block) (q : State) : (loop r).next q=dest r (pins q) := rfl

theorem swap (b : Bits) : pins (dest .both b)=(b.2,b.1) := by
  rcases b with ⟨l,r⟩;decide +revert +kernel

theorem rotate_pair (q : State) :
    pins ((loop .both).next q)=((pins q).2,(pins q).1) := swap _

theorem action (r q : Block) : (loop r).next q.phase=(r.step q).phase := by
  cases r <;> cases q <;> rfl

theorem guard (r : Block) : (loop r).next 0≠1 := by
  rw [show (0 : State)=Block.empty.phase by rfl,action];cases r <;> decide

def staged (r : Block) (z y : Row) (b : Bits) :=
  Pending (shift z (-253)) (Dense.load (route r).tape (supply 464 y)) b

variable {r : Block} {x y z : Row} {b : Bits} {q : State}

theorem staged_at (l : Down x ((loop r).make y)) (h : Mode x q) :
    staged r (run x 545) y (pins q) := by
  have a := Loop.released (p:=loop r) l h
  change (device.seq (route r)).Live (port x 41) (supply (loop r).drift y) (label q) at a
  rw [margin] at a
  have e := pending (s:=label q) (y:=Dense.load (route r).tape (supply 464 y)) a.split.1
  have d : write (port x 41)=shift (run x 545) (-253) := by
    rw [write,at533,after_after]
    funext j
    rw [Five.Guarded.after,shift,Ruler.frame,shift]
    congr 1;omega
  rwa [d] at e

theorem staged.pair (h : staged r z y b) :
    z (-253)=b.1 ∧ z (-250)=b.2 := Pending.raw h

theorem staged.read (h : staged r z y b) :
    run z 4 (-251)=b.1 ∧ run z 5 (-251)=b.2 := by
  have e := Pending.read h
  rw [show run (shift z (-253)) 4=shift (run z 4) (-253) from by
    funext i;exact Recurrent.translate z 4 253 i,
    show run (shift z (-253)) 5=shift (run z 5) (-253) from by
    funext i;exact Recurrent.translate z 5 253 i] at e
  exact e

def position (right : Bool) : Int := pin right-253

theorem staged.edit (h : staged r z y b) (right : Bool) :
    staged r (Recurrent.toggle z (position right)) y (flip right b) := by
  have e := Pending.edit h right
  have a : Recurrent.toggle (shift z (-253)) (pin right)=
      shift (Recurrent.toggle z (position right)) (-253) := by
    funext j
    simp only [Recurrent.toggle,shift,position]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  rwa [a] at e

theorem staged.aperture (h : staged r z y b) :
    Impact 464 (Five.Guarded.after z 573 1037) y (dest r b) := by
  have a := Pending.answer h
  have c := (route r).run a
  change Five.Held (Recurrent.frame _ (route r).cost) _ _ at c
  rw [width,←Recurrent.frame_add,Three.Cards.recurrent_after,face,
    show shift z (-253)=Five.Guarded.after z 0 253 from by
      funext j;simp [Five.Guarded.after,shift,Ruler.frame,run],
    after_after,after_after] at c
  have d := opening (q:=dest r b) (d:=464) (y:=y)
    (x:=Five.Guarded.after z 118 426) (by rw [dest,encode_decode];exact c)
  rw [after_after] at d
  exact d

theorem staged.send (h : staged r z y b) :
    Down (run z 6021) y ∧ Mode (run z 6021) (dest r b) := by
  have e := h.aperture.send
  rw [after_after,show 573+Quad.time 464=6021 by rfl,
    show 1037+Quad.cells 464=6021 by rfl,←Three.Cards.run_after] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
