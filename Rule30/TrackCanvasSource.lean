import Rule30.DoubleRelayBobbinTrackShape
import Rule30.HiddenTileHollyApexBank

/-!
A finite language of whole tapes in the eight-rule Track compiler. X and Y
are distinct alphabets for the two successive passes. The table sees
the current word. It takes no turn number, input identifier or halt date.
-/
namespace Rule30.TrackCanvas
open DoubleRelay.Bobbin
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
open TagRelay.Apex.Bank (phase value)
set_option Elab.async false
set_option maxHeartbeats 2000000

def payload (p : Bool) : Word := [false,p]
def machine (p : Bool) := Track.machine (payload p)
def source (p : Bool) := Track.Shape.table (payload p)

def seed (a b : Bool) : Word := [false,false,a,false,false,false,b]
def body (a b : Bool) : Word := [false,a,false,b]

def initial (a b : Bool) : Nibble := TagRelay.Apex.Bank.label a b false false
def pending (a b : Bool) : Nibble := TagRelay.Apex.Bank.label a b true false

/-- The first four entries store 00a000b. The next four store 0a0b.
The last eight encode short words and the empty word. -/
def book (p : Bool) (v : Nibble) : Weave.State :=
  if v.val < 4 then (false, seed (v.val.testBit 0) (v.val.testBit 1))
  else if v.val < 8 then (true, body (v.val.testBit 0) (v.val.testBit 1))
  else ([(false,[false]),(false,[false,p]),(true,[false,false]),
         (true,[false,false,true]),(true,[false,true,false]),
         (true,[false,false,false]),(false,[]),(true,[false])] : List Weave.State)[v.val-8]!

def successor (p : Bool) (v : Nibble) : Nibble :=
  [4,5,6,7,10,if p then 12 else 13,if p then 11 else 13,if p then 7 else 4,
   15,8,15,8,9,8,14,14][v.val]!

/-- Y uses a different physical packet. Its variable letters move one
register position to the right. -/
def yCode (v : Nibble) : Nibble := [0,2,1,15,4,13,9,3,6,7,8,10,11,12,5,14][v.val]!
def yValue (i : Nibble) : Nibble := [0,2,1,7,4,14,8,9,10,6,11,12,13,5,15,3][i.val]!

def writeX (i : Nibble) := yCode (value i)
def writeY (p : Bool) (i : Nibble) := phase (successor p (yValue i))

def xQueue (p : Bool) (v : Nibble) : CTS.Config (source p) :=
  Weave.start (machine p).compile (book p v)

def yQueue (p : Bool) (v : Nibble) : CTS.Config (source p) :=
  Weave.pivot (machine p).compile (book p v).1 (Weave.stream (machine p).compile (book p v))

theorem inverse (i : Nibble) : yCode (yValue i)=i ∧ yValue (yCode i)=i := by
  decide +revert +kernel

theorem start (p a b : Bool) :
    xQueue p (initial a b)=CTS.initial (source p) (Weave.input (seed a b)) := by
  cases a <;> cases b <;> rfl

theorem stored (p a b : Bool) :
    xQueue p (pending a b)=Weave.start (machine p).compile (true,body a b) := by
  cases a <;> cases b <;> rfl

theorem closure (p : Bool) (v : Nibble) :
    (machine p).turn (book p v)=book p (successor p v) := by
  decide +revert +kernel

theorem consumeX (p : Bool) (v : Nibble) :
    Code.pass (xQueue p v)=yQueue p v :=
  Weave.first _ _

theorem consumeY (p : Bool) (v : Nibble) :
    Code.pass (yQueue p v)=xQueue p (successor p v) := by
  rw [yQueue,Weave.second]
  change Weave.start _ (Weave.turn (machine p).compile (book p v))=_
  rw [Weave.Machine.exactly,closure]
  rfl

theorem xEmpty (p : Bool) (v : Nibble) : (xQueue p v).tape=[] ↔ phase v=5 := by
  decide +revert +kernel

theorem yEmpty (p : Bool) (v : Nibble) : (yQueue p v).tape=[] ↔ yCode v=5 := by
  decide +revert +kernel

theorem transfer (p a b : Bool) : successor p (initial a b)=pending a b := by
  decide +revert +kernel

end Rule30.TrackCanvas
