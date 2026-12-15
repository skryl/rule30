import Rule30.CompassBellApertureSevenDuetCircuit

/-!
A 70-tick transit contains a repeating ten-step sequence of computed
bits. This table certifies both the ordinary states and the effect
of changing only the current bit before each next state is produced.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop

abbrev Slot := Fin 10

def delay (k : Nat) : Nat := [0,1,11,37,48,49,50,54,60,61,70][k]!
def offset (k : Nat) : Nat := [29,28,23,18,14,15,16,15,17,16,14][k]!

def output (a b : Bool) (k : Nat) : Bool :=
  match k with
  | 2 => a && !b
  | 3 => a || !b
  | 5 => a
  | 7 => !a || b
  | 9 => b
  | _ => first a b

def duration (k : Slot) := delay (k.val+1)-delay k.val

structure Sample where
  margin : Nat
  ticks : Nat
  span : Nat
  word : Nat
  deriving Inhabited

def entry (k : Slot) (a b : Bool) : Sample :=
  [⟨2,12,57,0xb97b5820b0c161⟩, ⟨2,26,49,0x32b640b0c161⟩,
   ⟨2,33,45,0x22784b0c161⟩, ⟨4,54,64,0x75eb305860b0c161⟩,
   ⟨2,13,56,0x8f094c71996332⟩, ⟨2,27,48,0x5e93e1996332⟩,
   ⟨2,34,44,0x778cf996332⟩, ⟨4,55,63,0x1429d8ccb1996332⟩,
   ⟨2,23,51,0x64dc47b7256e4⟩, ⟨2,37,42,0xf5aff256e4⟩,
   ⟨2,44,38,0x3d0c7256e4⟩, ⟨4,65,59,0xcd15b92b7256e4⟩,
   ⟨2,49,34,0x2b54f35de⟩, ⟨2,63,29,0x12f535de⟩,
   ⟨1,0,47,0x3be32be0b5de⟩, ⟨3,21,67,0x1f3df2d779aef35de⟩,
   ⟨2,60,30,0x23cd5f40⟩, ⟨1,4,44,0xa53ba7b3f40⟩,
   ⟨1,11,42,0x34e94603f40⟩, ⟨3,32,60,0xf765ed02fa05f40⟩,
   ⟨2,61,30,0x34754161⟩, ⟨1,5,44,0xbdc8b89c161⟩,
   ⟨1,12,42,0x172f6b04161⟩, ⟨3,33,60,0x113c25860b0c161⟩,
   ⟨2,62,30,0x16956332⟩, ⟨1,6,44,0x847d8de6332⟩,
   ⟨1,13,41,0x11e1298e332⟩, ⟨3,34,59,0x3bc67ccb1996332⟩,
   ⟨2,66,28,0x5d6d23f⟩, ⟨1,10,42,0x239b5c0123f⟩,
   ⟨1,17,40,0xf6b906d23f⟩, ⟨3,38,56,0x8a500fe91fd23f⟩,
   ⟨1,2,45,0x1c542c5af6e4⟩, ⟨1,16,40,0x94677c56e4⟩,
   ⟨1,23,36,0xc9b88f6e4⟩, ⟨3,44,53,0x1e86392b7256e4⟩,
   ⟨1,3,45,0x6d666ca123f⟩, ⟨1,17,40,0xf6b906d23f⟩,
   ⟨1,24,36,0x7e8dd123f⟩, ⟨3,45,53,0x2cb4fe91fd23f⟩][4*k.val+a.toNat+2*b.toNat]!

def edited (k : Slot) (a b f : Bool) : Nat :=
  let x := (entry k a b).word
  if f then x ^^^ 2^offset k.val else x

def check (k : Slot) (a b : Bool) :=
  let t := entry k a b
  let j := offset (k.val+1)
  sliceCheck t.margin t.ticks t.span t.word=true ∧
  t.word.testBit (offset k.val)=output a b k.val ∧
  ∀ f : Bool,
    Motion.check 1 (j+1) (fun y => y.testBit j == (output a b (k.val+1) ^^ f))
      (portion (726+delay k.val) (duration k)) ⟨t.span,[(edited k a b f)%2^t.span]⟩=true

set_option maxHeartbeats 60000000
set_option maxRecDepth 30000

theorem verified (k : Slot) (a b : Bool) : check k a b := by
  revert b a k
  unfold check
  decide +kernel

theorem bounds (k : Slot) (a b : Bool) :
    let t := entry k a b
    offset k.val<t.span ∧ advance a+t.margin≤8 ∧
    7*rounds a b+70*(8-advance a-t.margin)+t.ticks=726+delay k.val ∧
    delay k.val+duration k=delay (k.val+1) ∧ delay (k.val+1)≤70 ∧
    0<duration k := by decide +revert +kernel

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
