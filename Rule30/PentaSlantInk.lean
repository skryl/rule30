import Rule30.PentaSlantReplace

/-! Two sets of local readings on the same payload. At an input phase four
cells display the source frame. A subsequent phase gives a contiguous
three-bit output and a separate validity cell. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance
set_option Elab.async false

def polarity (x b : Bool) := x ^^ b
def offset (x : Bool) : Nat := if x then 249 else 197
def digit (x : Bool) : Nat := if x then 250 else 197
def tag (x : Bool) : Nat := if x then 253 else 204
def startPhase (x : Bool) : Nat := if x then 5 else 13
def issue (_ : Bool) : Nat := 9
def rawAt (x : Bool) : List Nat :=
  if x then [245,249,250,253] else [197,198,199,203]
def outAt (x : Bool) := [offset x,offset x+1,offset x+2]
def triple (x b : Bool) : Word := [b && (!x),x && b,false]
def report (x b : Bool) : Word := if b then triple x b else []
def read (z : Row) (j : Int) (is : List Nat) := is.map (fun i => z (j+↑i))

theorem printed (x : Bool) (w : Word) : words x w=w.flatMap (report x) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [one,ih,List.flatMap_cons]
    cases x <;> cases b <;> rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem inside : ∀x b : Bool,
    let z := polarity x b
    (rawAt x).map (plate z (startPhase x)).testBit=frame x b ∧
    (plate z (startPhase x)).testBit (digit x)=b ∧
    (outAt x).map (plate z (issue x)).testBit=triple x b ∧
    (plate z (issue x)).testBit (tag x)=b ∧
    (plate z (issue x)).testBit (digit x)=b := by
  decide +kernel

variable (k : Nat) (u : Word) (x b : Bool) (v : Word)

theorem observe (t p : Nat) (l : t<crossing u+48) (d : t%17=p%17) (is : List Nat)
    (a : ∀i∈is,i<8226) :
    read (run (slot k u b v) t) (site k u v t) is=is.map (plate b p).testBit := by
  apply List.map_congr_left
  intro i h
  rw [sample k u b v t l _ (a i h),plate,plate,show (t+3)%17=(p+3)%17 by omega]

theorem pin (t p : Nat) (l : t<crossing u+48) (d : t%17=p%17)
    (i : Nat) (a : i<8226) :
    run (slot k u b v) t (site k u v t+↑i)=(plate b p).testBit i := by
  rw [sample k u b v t l _ a,plate,plate,show (t+3)%17=(p+3)%17 by omega]

def pinAt (k : Nat) (u : Word) (x : Bool) (v : Word) (t : Nat) :=
  site k u v t+↑(digit x)

theorem originals (t : Nat) (l : t<crossing u+48) (d : t%17=startPhase x) :
    let z := run (slot k u (polarity x b) v) t
    read z (site k u v t) (rawAt x)=frame x b ∧ z (pinAt k u x v t)=b := by
  have h : t%17=startPhase x%17 := by rw [d];cases x <;> rfl
  dsimp only
  rw [observe k u _ v t _ l h _ (by cases x <;> simp [rawAt] <;> omega),
    pinAt,pin k u _ v t _ l h _ (by cases x <;> decide)]
  exact ⟨(inside x b).1,(inside x b).2.1⟩

def visible (z : Row) (j : Int) (x : Bool) :=
  if z (j+↑(tag x)) then read z j (outAt x) else []

theorem issued (t : Nat) (l : t<crossing u+48) (d : t%17=issue x) :
    let z := run (slot k u (polarity x b) v) t
    let j := site k u v t
    read z j (outAt x)=triple x b ∧ z (j+↑(tag x))=b ∧ z (pinAt k u x v t)=b ∧
    visible z j x=report x b := by
  have h : t%17=issue x%17 := by rw [d];cases x <;> rfl
  dsimp only
  unfold visible
  rw [observe k u _ v t _ l h _ (by cases x <;> simp [outAt,offset] <;> omega),
    pinAt,pin k u _ v t _ l h (tag x) (by cases x <;> decide),
    pin k u _ v t _ l h (digit x) (by cases x <;> decide)]
  obtain ⟨_,_,a,e,f⟩ := inside x b
  rw [a,e,f]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Penta.Slant
