import Rule30.TrackSpoolSpindlePortalShadeLatchRotor
import Rule30.TrackSpoolSpindlePortalShadeLatchPort

/-!
Add an independent input to the two generated sum bits. First the
two bits occupy a standard five-ray register. The choice of two
fixed adapters selects disjoint four-state subsets of the eight
phases. Duration and total width are identical.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
namespace Rotor
variable {q : Index} {g u : List Op} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

def dock (b : Bool) : Nat := if b then 0x6ed3a8 else 0x3772ba
def widthIn (b : Bool) := if b then 23 else 22
def pathIn := digits "202012202122012"
def front (b : Bool) (s : Tape) := plate (dock b) (widthIn b) pathIn s

theorem checkIn (q : State) (b : Bool) :
    examine (widthIn b-2) (dock b) [] (tag q) pathIn=true ∧
    read (survey (widthIn b-2) (dock b) (tag q) 15) (widthIn b-5) 5 q.word=true := by
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;> cases b <;> decide +kernel

theorem armed {q : State} (l : 2≤n) (h : Future x n (tag q))
    (d : drop x n=front b s) :
    drop (steps x 15) (n+(widthIn b-5))=Latch.join q s := by
  have e : examine (widthIn b-2) (dock b) (trace x n 4) (tag q) pathIn=true := by
    rw [←(checkIn q b).1]
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have g : widthIn b-2+2=widthIn b := by cases b <;> rfl
  have u : drop x n=plate (dock b) (widthIn b-2+2) pathIn s := by rw [g];exact d
  apply Latch.together (see l (Stage.unpack u).1 h (checkIn q b).2 (by cases b <;> decide))
  rw [show n+(widthIn b-5)+5=n+(widthIn b-2+2) by cases b <;> rfl]
  exact pass l h u e rfl

def port (b : Bool) : Nat := if b then 0x739b74f59e848069 else 0x2af178fccbc9bc0ce
def widthOut (b : Bool) := if b then 66 else 67
def pathOut (b : Bool) := if b then digits "0121201212012201220122121212222121212120122"
  else digits "1212121212220202021200212222222012202121222"
def adapt (b : Bool) (s : Tape) := plate (port b) (widthOut b) (pathOut b) s
def bits (q : State) (b : Bool) := q.word+32*port b
def encode (q : State) (b : Bool) : Index :=
  match b,q.lo,q.hi with
  | false,false,false => 3
  | false,true,false => 1
  | false,false,true => 2
  | false,true,true => 4
  | true,false,false => 0
  | true,true,false => 6
  | true,false,true => 7
  | true,true,true => 5

theorem injective (q r : State) (a b : Bool) (e : encode q a=encode r b) :
    q=r ∧ a=b := by
  rcases q with ⟨u,v⟩
  rcases r with ⟨g,h⟩
  cases u <;> cases v <;> cases g <;> cases h <;> revert e a b <;> decide +kernel

theorem checkOut (q : State) (b : Bool) :
    free (widthOut b+3) (Range.pack (bits q b) (widthOut b+3)) (pathOut b)=true ∧
    read (band (Range.pack (bits q b) (widthOut b+3)) 43) (widthOut b-4) 9
      (word (encode q b))=true := by
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;> cases b <;> decide +kernel

theorem formed (q : State) (b : Bool) (s : Tape) (j : Nat) (l : j<widthOut b+5) :
    Latch.join q (adapt b s) j=(bits q b).testBit j := by
  have p (q : State) (b : Bool) (j : Fin (widthOut b+5)) :
      (if j.val<5 then q.word.testBit j.val else (port b).testBit (j.val-5))=
      (bits q b).testBit j.val := by
    rcases q with ⟨u,v⟩
    cases u <;> cases v <;> cases b <;> decide +revert +kernel
  rw [Latch.join,Rec.concat,←show (if j<5 then q.word.testBit j else (port b).testBit (j-5))=
    (bits q b).testBit j from p q b ⟨j,l⟩]
  split
  · rfl
  rw [adapt,plate,Rec.concat,if_pos (by omega)]

theorem enter {q : State} (l : 2≤n) (d : drop x n=Latch.join q (adapt b s)) :
    drop (steps x 43) (n+(widthOut b-4))=join (encode q b) s := by
  have w : Window x n (widthOut b+3+2) (bits q b).testBit :=
    fun j e=>(congrFun d j).trans (formed q b s j e)
  have g := checkOut q b
  apply together
  · exact see (v:=[]) (t:=43) l w rfl (by rw [survey];exact g.2) (by cases b <;> decide)
  have p : Future x (n+widthOut b+5) (pathOut b) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm 2 n] at w ⊢
    exact free_ok (Range.inside w) g.1
  have t : trace (steps x 43) (n+widthOut b+5) 43=(pathOut b).reverse := by
    rw [Future,show (pathOut b).length=43 by cases b <;> rfl] at p
    exact p
  rw [show n+(widthOut b-4)+9=n+widthOut b+5 by cases b <;> rfl,
    Repeat.before,t,show n+widthOut b+5=n+5+widthOut b by omega,Rec.split x,
    Rec.split x,d,Latch.join,Rec.tail,adapt,plate,Rec.tail,Repeat.packed]

end Rotor
end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
