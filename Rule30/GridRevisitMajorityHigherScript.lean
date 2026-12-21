import Rule30.GridRevisitMajorityHigherRepeat
import Rule30.LampStopBorrowScript
import Rule30.LampStopBorrowTripleChain

/-!
The newly written neighbor becomes the incoming register of an ordinary serial program. A program may contain boolean operations and whole little-endian subtractions. Every later suffix starts from its generated carry.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Repeat
open Field.Crystal
open LampStop.Borrow (Port)
open Diagonal (Digit)

def wire (v : List Digit) : Tape
  | 0 => false
  | j+1 => Diagonal.Packets.realize (LampStop.Borrow.tape v) (-↑j)

def span (v : List Digit) := 1+2*v.length
def origin (t p : Nat) : Int := ↑t-↑p-1

variable {x z : Tape} {n j p k t l a : Nat} {b d : Bool} {v : List Digit}

theorem interpret (h : Loaded (steps x t) p (span v) b (wire v)) :
    Port (Rule30.run (RingScan.row x) t) (origin t p) b v := by
  have cell (m : Nat) (e : m<span v) :
      Rule30.run (RingScan.row x) t (↑t-↑(p+1+m:Nat))=wire v m := Board.tap (h.2 m e)
  let y := Rule30.run (RingScan.row x) t
  have z : y=LampStop.Borrow.setup (origin t p) y (false,b) v := by
    funext i
    rw [LampStop.Borrow.setup]
    split
    next l =>
      let m := (origin t p-1-i).toNat
      have r := cell (m+1) (by unfold span m;omega)
      unfold origin at l
      rw [show (↑t-↑(p+1+(m+1):Nat):Int)=i by unfold m origin;omega,wire,
        show (-↑m:Int)=i-(origin t p-1) by unfold m origin;omega] at r
      exact r
    split
    next e =>
      subst i
      rw [show origin t p=↑t-↑(p+1+0:Nat) by unfold origin;omega]
      exact cell 0 (by unfold span;omega)
    split
    next e =>
      subst i
      rw [show origin t p+1=↑t-↑p by unfold origin;omega]
      exact Board.tap h.1
    rfl
  change Port y _ _ _
  rw [z]
  exact LampStop.Borrow.Port.load _ _ _ _

def cable (k : Nat) (d : Bool) (v : List Digit) := load (stage k d (wire v))
def elapsed (k a : Nat) (v : List Digit) := delay k (stride (span v) a)

theorem route (hn : 2≤n) (e : index k%2=0)
    (h : live x n (power k (stride (span v) a)) b) (g : drop x n=cable k d v) :
    Port (Rule30.run (RingScan.row x) (elapsed k a v)) (origin (elapsed k a v) (output n k))
      (d ^^ !b) v := interpret (active hn e h g)

theorem program {u : List LampStop.Borrow.Script.Job} (hn : 2≤n) (e : index k%2=0)
    (h : live x n (power k (stride (span (LampStop.Borrow.Script.code u)) a)) b)
    (g : drop x n=cable k d (LampStop.Borrow.Script.code u)) :
    let t := elapsed k a (LampStop.Borrow.Script.code u)
    let r := LampStop.Borrow.Script.ticks u
    Rule30.run (RingScan.row x) (t+r) (↑t-↑(output n k)-↑r)=
      LampStop.Borrow.Script.value (d ^^ !b) u := by
  have f := LampStop.Borrow.Script.final (route hn e h g)
  rw [←run_add,origin,show ∀t p r : Int,t-p-1-r+1=t-p-r by omega] at f
  exact f

theorem trial {u : List LampStop.Borrow.Script.Job} (hn : 2≤n) (e : index k%2=0)
    (h : live x n (power k (stride (span (LampStop.Borrow.Script.code u)) a)) b)
    (g : drop x n=cable k d (LampStop.Borrow.Script.code u)) (c : Bool) :
    let t := epoch k (stride (span (LampStop.Borrow.Script.code u)) a)
    let r := LampStop.Borrow.Script.ticks u
    Board.after (Board.put (RingScan.row x) t (n+12) (!c)) t (wait k+r)
      (output n k+2*r)=LampStop.Borrow.Script.value (d ^^ !c) u := by
  have f := LampStop.Borrow.Script.final (interpret (editedActive hn e h g c))
  rw [←run_add,origin,show ∀t p r : Nat, (↑t:Int)-↑p-1-↑r+1=↑(t+r:Nat)-↑(p+2*r:Nat)
    by intros;omega] at f
  apply Board.edited
  rw [←run_eq]
  simpa only [atTime,Cascade.frame,Int.zero_add] using f

end Higher.Lever.Repeat

end Rule30.Grid.Revisit.Majority
