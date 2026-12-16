import Rule30.HiddenTileHollyFourCore

/-! Each 208 ticks the four bits return 96 cells farther west.
The selector has a fixed duration independent of both the stored
word and the word being tested. It discharges the store to a
normal three-site Holly packet with a user-specified continuation. -/
namespace Rule30.HiddenTile.Holly.Home.Four
open Recurrent (frame frame_zero frame_add)
open Ivy.Bud (Stored)

def carry (k : Nat) (y : Row) := batch (List.replicate k 431285) y
def wait (k : Nat) (y : Row) := batch (List.replicate k 52183) y
def turns (j : Nibble) := (29-j.val)%16
def test (j : Nibble) (y : Row) :=
  carry (1+turns j) (batch readKey (wait (15-turns j) y))
def answer (i j : Nibble) : Value := if i=j then 4 else 7
def drive (n : Nat) (j : Nibble) (y : Row) := carry (16*n) (test j y)
def loadAt (i : Nibble) (y : Row) := fun a : Int =>
  if a<0 then y a else (shell i).testBit a.toNat
def duration (n : Nat) := 13*(16*n+21)
def distance (n : Nat) : Int := 6*(16*(n:Int)+21)

variable {x y : Row} {i j : Nibble} {k n : Nat} {v : Value}

theorem loaded (y : Row) (i : Nibble) : Store (loadAt i y) y i := by
  refine ⟨fun j h => if_pos h,?_⟩
  intro j _
  simp [loadAt,show ¬(j:Int)<0 by omega]

theorem loop (g : Store x (carry k y) i) : Store (frame x k) y (shiftBy i k) := by
  induction k generalizing x i with
  | zero =>
    have e : shiftBy i 0=i := by ext;unfold shiftBy;dsimp;omega
    rw [frame_zero,e]
    exact g
  | succ k ih =>
    have a : carry (k+1) y=batch advance (carry k y) := by
      rw [carry,List.replicate_succ];rfl
    rw [a] at g
    have e : shiftBy i (k+1)=shiftBy (shiftBy i 1) k := by
      ext;unfold shiftBy;dsimp;omega
    rw [e,Nat.add_comm k 1,frame_add]
    exact ih (pass g)

theorem cycles (g : Store x (carry (16*n) y) i) : Store (frame x (16*n)) y i := by
  have e : shiftBy i (16*n)=i := by ext;unfold shiftBy;dsimp;omega
  exact e ▸ loop g

theorem idle (h : v=4 ∨ v=7) (g : Packet x (wait k y) v) : Packet (frame x k) y v := by
  induction k generalizing x with
  | zero => rw [frame_zero];exact g
  | succ k ih =>
    have a : wait (k+1) y=batch holdKey (wait k y) := by
      rw [wait,List.replicate_succ];rfl
    rw [a] at g
    rw [Nat.add_comm k 1,frame_add]
    exact ih (keep h g)

theorem eqTest (i j : Nibble) : classify (shiftBy i (1+turns j))=answer i j := by
  decide +revert +kernel

theorem select (g : Store x (test j y) i) : Packet (frame x 21) y (answer i j) := by
  have a := read (loop (k:=1+turns j) (y:=batch readKey (wait (15-turns j) y)) g)
  rw [eqTest] at a
  have b := idle (k:=15-turns j) (y:=y) (by unfold answer;split <;> simp) a
  rw [←frame_add,←frame_add,show 1+turns j+(5+(15-turns j))=21 by unfold turns;omega] at b
  exact b

theorem discharge (g : Store x (drive n j y) i) :
    Packet (frame x (16*n+21)) y (answer i j) := by
  rw [frame_add]
  exact select (cycles (n:=n) (y:=test j y) g)

theorem carry_add (a b : Nat) (y : Row) : carry (a+b) y=carry a (carry b y) := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add,carry,List.replicate_succ,batch]
    change (command 431285).load (carry (a+b) y)=_
    rw [ih]
    unfold carry;rw [List.replicate_succ];rfl

theorem retain (g : Store x (drive n j y) i) (a : Nat) (l : a≤n) :
    Store (frame x (16*a)) (drive (n-a) j y) i := by
  apply cycles
  rw [drive,←carry_add,show 16*a+16*(n-a)=16*n by omega]
  exact g

theorem atCycle (g : Store x (drive n j y) i) (a : Nat) (l : a≤n) :
    run x (208*a+1) (1-96*↑a)=(digits i).val.testBit 3 ∧
    run x (208*a+1) (7-96*↑a)=(digits i).val.testBit 2 ∧
    run x (208*a+1) (19-96*↑a)=(digits i).val.testBit 1 ∧
    run x (208*a+1) (26-96*↑a)=(digits i).val.testBit 0 := by
  have h := retain g a l
  have e : drive (n-a) j y=batch advance
      (carry (16*(n-a)+turns j) (batch readKey (wait (15-turns j) y))) := by
    rw [drive,test,←carry_add,show 16*(n-a)+(1+turns j)=1+(16*(n-a)+turns j) by omega,
      carry_add];rfl
  rw [e] at h
  have s := pins h
  have v (b : Int) : run (frame x (16*a)) 1 b=run x (208*a+1) (b-96*↑a) := by
    unfold frame;rw [Recurrent.translate,←run_add]
    congr 1 <;> omega
  simp only [v] at s
  exact s

end Rule30.HiddenTile.Holly.Home.Four
