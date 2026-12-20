import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystal

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The 82-ray record rotates the 48-tick carrier by six ticks.
After 54 ordinary ticks, the original frame is restored.
Three choices of a first departing digit will use this record.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
def pulse48 := digits "201221200212221212222021212212122121221202021222"
def phase48 := digits "021222201221200212221212222021212212122121221202"
def prefix54 := phase48++phase48.take 6
def cell : Nat := 0xe1d7b39e3e77a9fbcaf3
def wire (s : Tape) := plate 82 cell prefix54 s
def mark (j : Nat) := pulse48++pulse48.take j++[warm]
def mode (x : Tape) (n i j : Nat) := Future x n (film pulse48.reverse i (mark j))
def admitted (j : Nat) := j=0 ∨ j=22 ∨ j=47

theorem along : Steady pulse48.reverse phase48.reverse cell 82 := by
  apply steady <;> decide +kernel

theorem rotate (i : Nat) (u : Trace) :
    film phase48.reverse i (prefix54++u)=prefix54++film pulse48.reverse i u := by
  have f (j : Nat) :
      (Twin.train phase48.reverse [] j).reverse++prefix54=
      prefix54++(Twin.train pulse48.reverse [] j).reverse := by
    induction j with
    | zero => rw [Twin.train,Twin.train,List.reverse_nil,List.nil_append,List.append_nil]
    | succ j ih =>
      rw [Twin.train,Twin.train,List.reverse_append,List.reverse_append,List.reverse_reverse,
        List.reverse_reverse,List.append_assoc,show phase48++prefix54=prefix54++pulse48 by rfl,
        ←List.append_assoc,ih,List.append_assoc]
  rw [film,film,←List.append_assoc,f,List.append_assoc]

theorem advance (e : Piece (mark j) (prefix54++mark j) 82 cell)
    (hn : 2≤n) (h : mode x n i j) (d : drop x n=wire s) :
    mode (steps x 54) (n+82) i j ∧ drop (steps x 54) (n+82)=s := by
  have p : Piece (film pulse48.reverse i (mark j))
      (film phase48.reverse i (prefix54++mark j)) 82 cell := e.lift along rfl i
  rw [rotate] at p
  exact p.clock hn h d

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
