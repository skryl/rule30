import Rule30.ForwardLoomTandemWire

namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control

def leftBit (u : Word) := u.head?.getD false
def rightBit (u : Word) := u.tail.head?.getD false
def more (u : Word) := u.tail.tail
def code := FeedRail.encoding (fun _ => 0) (fun u => width (more u))
    (fun u => west (leftBit u) (rightBit u) (more u)) (fun _ => 106)

theorem installed (b c : Bool) (w : Word) : code.row (b::c::w)=input b c w := by
  have e := FeedRail.encoded (fun _ => 0) (fun u => width (more u))
    (fun u => west (leftBit u) (rightBit u) (more u)) (fun _ => 106)
    (b::c::w) (finite b c w)
  rw [code,e]
  funext i
  rw [FeedRail.shift]
  change input b c w (i-0)=input b c w i
  rw [Int.sub_zero]

theorem common (w : Word) (x y : Bool) (u v : Bool) :
    LeftOf (run (input x y w) 268) (run (input u v w) 268) 15 := by
  have g : stock x y%2^15=stock u v%2^15 :=
    (incoming x y).1.trans (incoming u v).1.symm
  exact Recall.erased (prepare x y) (prepare u v) (s:=15) (k:=48) g (rail w)

end Rule30.ForwardLoom.Tandem
