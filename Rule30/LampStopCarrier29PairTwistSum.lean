import Rule30.LampStopCarrier29PairTwistOrder

/-! The signed lag is a sum of independently encoded products. The ordinary departure word is restored after every group. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Twist

structure Group where
  bit : Bool
  ops : List Command
  deriving Repr,DecidableEq

def Group.code (g : Group) : List Piece := some (.load g.bit) :: (lines g.ops ++ [some .release])

def code : List Group → List Piece
  | [] => []
  | g::w => g.code ++ code w

def commands : List Group → Nat
  | [] => 0
  | g::w => g.ops.length+commands w

def gain : List Group → Nat
  | [] => 0
  | g::w => added g.bit g.ops+gain w

def sum : List Group → Int
  | [] => 0
  | g::w => balance g.bit g.ops+sum w

def displacement (w : List Group) := 527*w.length+2488*commands w
def shift (w : List Group) := 3*w.length+22*commands w
def nominal (w : List Group) := 374*w.length+1863*commands w
def delay (w : List Group) := 374*w.length+1834*commands w+29*gain w

theorem signed (w : List Group) : (delay w:Int)=nominal w+29*sum w := by
  have eq : (gain w:Int)=commands w+sum w := by
    induction w with
    | nil => rfl
    | cons g w ih =>
      rw [gain,sum,commands]
      have := score g.bit g.ops
      omega
  unfold delay nominal
  omega

theorem compose (u v : List Group) : code (u++v)=code u++code v := by
  induction u with
  | nil => rfl
  | cons g u ih => rw [List.cons_append,code,code,ih,List.append_assoc]

theorem more (u v : List Command) : lines (u++v)=lines u++lines v := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,lines,lines,ih,List.append_assoc]

variable {x : Row} {n p t : Nat} {v : List Piece} {g : Group}

theorem group (h : Arrival x n p t) (l : 2≤n) (s : Tape x n p (g.code++v)) :
    Arrival x (n+527+2488*g.ops.length) (p+3+22*g.ops.length)
      (t+374+1834*g.ops.length+29*added g.bit g.ops) ∧
    Tape x (n+527+2488*g.ops.length) (p+3+22*g.ops.length) v := by
  rw [Group.code,List.cons_append,List.append_assoc] at s
  obtain ⟨e,s⟩ := s
  obtain ⟨i,f,a⟩ := runLines g.ops (load (b:=g.bit) h l e) (by omega) s
  rw [show n+527+2488*g.ops.length=n+328+2488*g.ops.length+199 by omega,
    show p+3+22*g.ops.length=p+2+22*g.ops.length+1 by omega,
    show t+374+1834*g.ops.length+29*added g.bit g.ops=
      t+230+1834*g.ops.length+29*added g.bit g.ops+144 by omega]
  exact ⟨release i (by omega) f,a⟩

theorem advance (u : List Group) (h : Arrival x n p t) (l : 2≤n)
    (s : Tape x n p (code u++v)) :
    Arrival x (n+displacement u) (p+shift u) (t+delay u) ∧
    Tape x (n+displacement u) (p+shift u) v := by
  induction u generalizing n p t with
  | nil => simpa [displacement,commands,shift,delay,gain] using And.intro h s
  | cons g u ih =>
    rw [code,List.append_assoc] at s
    obtain ⟨a,d⟩ := group h l s
    have r := ih a (by omega) d
    rw [show n+displacement (g::u)=n+527+2488*g.ops.length+displacement u by
          unfold displacement;rw [commands,List.length_cons];omega,
        show p+shift (g::u)=p+3+22*g.ops.length+shift u by
          unfold shift;rw [commands,List.length_cons];omega,
        show t+delay (g::u)=t+374+1834*g.ops.length+29*added g.bit g.ops+delay u by
          unfold delay;rw [commands,List.length_cons,gain];omega]
    exact r

end Twist
end Rule30.LampStop.Carrier29.Pair
