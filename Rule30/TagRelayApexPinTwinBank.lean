import Rule30.TagRelayApexPinTwin
import Rule30.TagRelayApexRead

/-! Two consecutive visits can fill a four-bit register. At both
visits the low and high sites are independently replaceable. The
first pair becomes the two generated operands of the second visit.
A later Apex launch reads all four admitted bits on one row. -/
namespace Rule30.TagRelay.Apex.Pin.Twin.Bank
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed place)

def put : Table := fun _ a => encode a
def tape (f : Table) (y : Row) := drive put (drive f y)
def input (f : Table) (y : Row) (u : Pair) := place (tape f y) (encode u)

def enter (x : Row) (a : Pair) := run (write x a) 101941
def fill (x : Row) (a b : Pair) := enter (enter x a) b

variable {x y : Row} {m : Pair} {f : Table}

theorem ready (f : Table) (y : Row) (m : Pair) :
    Ready (input f y m) (tape f y) (encode m) := placed _ _

theorem first (g : Ready x (tape f y) (encode m)) (a : Pair) :
    Ready (enter x a) (drive f y) (encode a) :=
  result (f:=put) (m:=m) (y:=drive f y) g a

theorem retained (g : Ready x (tape f y) (encode m)) (a : Pair) :
    read (enter x a)=a := sample (first g a)

theorem second (g : Ready x (tape f y) (encode m)) (a b : Pair) :
    Ready (fill x a b) y (f a b) := result (first g a) b

theorem next (g : Ready x (tape f y) (encode m)) (a : Pair) :
    Ready (run (enter x a) 542105) y (f a a) := ordinary (first g a)

theorem raw (g : Ready x (tape f y) (encode m)) :
    Ready (run x 1084210) y (f m m) := by
  have h : Ready (run x 542105) (drive f y) (encode m) :=
    ordinary (f:=put) (y:=drive f y) g
  have e := ordinary h
  rwa [←run_add] at e

/-- Choose the phase that displays the input on the four launch taps. -/
def label (i : Nibble) : Nibble := [12,9,11,1,0,6,10,15,3,2,14,5,4,8,7,13][i.val]!
def unpack (i : Nibble) : Nibble := ⟨value i%16,Nat.mod_lt _ (by decide)⟩
def pack (a b : Pair) : Nibble :=
  ⟨(index a+4*index b)%16,Nat.mod_lt _ (by decide)⟩
def store : Table := fun a b => label (pack a b)
def low (i : Nibble) := digits i.val
def high (i : Nibble) := digits (i.val/4)

theorem display_label (i : Nibble) : value (label i)=i.val := by decide +revert +kernel

theorem restored (i : Nibble) : unpack (label i)=i := by decide +revert +kernel

theorem dual (i : Nibble) : pack (low i) (high i)=i := by decide +revert +kernel

theorem packed (a b : Pair) : (pack a b).val=index a+4*index b := by
  rcases a with ⟨a,b'⟩
  rcases b with ⟨c,d⟩
  decide +revert +kernel

theorem exact_bits (a b : Pair) : low (pack a b)=a ∧ high (pack a b)=b := by
  rcases a with ⟨a,b'⟩
  rcases b with ⟨c,d⟩
  decide +revert +kernel

theorem recalled (g : Ready x (tape store (load y)) (encode m)) (a b : Pair) :
    taps (run (fill x a b) 662)=index a+4*index b := by
  rw [(display (second g a b)).2,store,display_label,packed]

theorem filled (g : Ready x (tape store y) (encode m)) (i : Nibble) :
    Ready (fill x (low i) (high i)) y (label i) := by
  have h := second g (low i) (high i)
  rwa [store,dual] at h

/-- The next stationary instruction can use the two pairs jointly,
including both freshly written bits from the earlier return. -/
theorem calculate (h : Nibble → Nibble)
    (g : Ready x (tape store ((Bridge.compile (fun j => h (unpack j))).tape y)) (encode m))
    (a b : Pair) : Ready (run (fill x a b) 541678) y (h (pack a b)) := by
  have e := Bridge.update (fun j => h (unpack j)) (y:=y) (second g a b)
  simpa only [store,restored] using e

end Rule30.TagRelay.Apex.Pin.Twin.Bank
