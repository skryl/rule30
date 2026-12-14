import Rule30.Quad.CommandPair

/-!
Two independent input bits, two write times and two dedicated records.
The cyclic program uses the same two bits at four more selective gates.
-/
namespace Rule30.Quad.Command.Pair
open Fresh (assign)
open Remote (fill)

def ops : List Op := List.replicate 19 .imply ++
  [.keep,.invert,.invert,.invert,.invert,.keep,.keep,.keep,.invert,.invert,
   .keep,.keep,.keep,.imply,
   .keep,.invert,.keep,.keep,.invert,.keep,.keep,.invert,.keep,.invert,.keep,
   .keep,.invert,.invert,.imply,
   .invert,.keep,.invert,.invert,.keep,.keep,.keep,.invert,.keep,.invert,
   .keep,.keep,.keep,.invert,.imply,
   .keep,.imply,.erase,.set]

def P : Program := ⟨.imply,.set::.imply::.set::ops⟩
def Q := P.rotate.rotate
def R := Q.rotate.rotate

theorem firstSlot : Slot P := ⟨rfl,rfl⟩
theorem secondSlot : Slot Q := ⟨rfl,rfl⟩
theorem length : ops.length=67 := by decide
theorem total : P.ops.length=71 := by decide

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem layout : ∀ i : Fin 67, (current R i.val).op=ops[i.val]'(by rw [length];omega) :=
  by decide +kernel

theorem unique : ∀ i : Fin 67, ((current R i.val).op=.erase ↔ i.val=65) :=
  by decide +kernel

theorem returns : current R 67=P := by
  have e : (current R 67).op=P.op ∧ (current R 67).rest=P.rest := by decide +kernel
  change Program.mk (current R 67).op (current R 67).rest=P
  rw [e.1,e.2]

theorem finalSet : (current R 66).op=.set := by decide +kernel

def base : Nat := 38548446007904456
def word (p q : Bool) := base+p.toNat+2*q.toNat
def initial (p q : Bool) := seed P true (word p q)
def entry (p q : Bool) := payload true (word p q)

inductive Mode where
  | natural
  | issue
  | storage
  deriving DecidableEq, Repr

def source (m : Mode) (p : Bool) := if m=.natural then p else true
def write (m : Mode) (p : Bool) := if m=.storage then true else p
def begin (m : Mode) (p q : Bool) := initial (source m p) (source m q)
def beginWord (m : Mode) (p q : Bool) := entry (source m p) (source m q)
def middle (m : Mode) (p q : Bool) := stage (begin m p q) (write m p)
def middleWord (m : Mode) (p q : Bool) := record (beginWord m p q) (write m p)
def loaded (m : Mode) (p q : Bool) := stage (middle m p q) (write m q)
def loadedWord (m : Mode) (p q : Bool) := record (middleWord m p q) (write m q)
def row (m : Mode) (p q : Bool) := assign (assign (loaded m p q) 1081 p) 537 q
def register (m : Mode) (p q : Bool) := fill (fill (loadedWord m p q) 1080 p) 536 q

theorem pair (p q : Bool) : initial p q 7=p ∧ initial p q 8=q :=
  by cases p <;> cases q <;> decide +kernel

theorem agrees (p q b c : Bool) (i : Int) (a : i≠7) (d : i≠8) :
    initial p q i=initial b c i := by
  rw [initial,initial,seed,seed]
  split
  · rfl
  have z : ∀ p q : Bool, entry p q=entry false false |||
      (p.toNat <<< 6) ||| (q.toNat <<< 7) := by decide +kernel
  change (entry p q).testBit (i-1).toNat=(entry b c).testBit (i-1).toNat
  have f (v : Bool) (n : Nat) (ne : (i-1).toNat≠n) :
      (v.toNat <<< n).testBit (i-1).toNat=false := by
    cases v <;> simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] <;> omega
  rw [z p q,z b c,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,
    f p 6 (by omega),f q 7 (by omega),f b 6 (by omega),f c 7 (by omega)]

end Rule30.Quad.Command.Pair
