import Rule30.ForwardLoomBraidTrioLanes

/-! Three-input truth tables and matching west commands. Both columns
are packed little-endian. Entry 0 uses the least significant field.
The proof below checks the order, widths and selected truth tables. -/
namespace Rule30.ForwardLoom.Braid.Trio
open Routing (Op)
open Packet (Has agree evolve)
open Plan.Packed (join)

abbrev Mode := Fin 88
def truth (m : Mode) : Nat :=
  (0xfffefdfcf7f5f4efeeedebeae8dfdddcd7d5d4cfcdcccabfbdbcbbbab9b4abaaa8a2a09f9a99988c8b8a898882807f7d777675746f67665f5d575554514c46454442403735333028232221201715141311100b0a08020100 >>> (8*m.val)) % 256
def command (m : Mode) : Nat :=
  (0x4bc68123ba46d0477d60829f110ca9b643052c542182a82e841ce24143b93c1fc44b3bc771dc4f776a919813c1e753ed5343767a0a790bd67725559b414bc9171dc5889090f6708419420a8c01a1e210a6ed919e4079d4320e7995177b37a1e95a3916748c27cb3eaf598385b16a5bcbc6a364a4412c69cb151e7bd1059b54ea9949d6a1a9286fce5201ab729680c11a302bd2949f4b00de920292075286a1292cbe463642a72c44159b9eadf582a7b1ae80d64eb791a6056ece241582235608913d8d088cca463013d7a704325cc302858b50d3c07f41566e1e0ea2a87e2a2475430364d08c0290acc2ae97153c201055b >>> (22*m.val)) % 4194304

def eval (m : Mode) (a b c : Bool) :=
  (truth m).testBit (4*a.toNat+2*b.toNat+c.toNat)
def readGate (m : Mode) (p : Bool) : Op := ⟨15,22,command m ^^^ p.toNat,11⟩
def rebuild (s : Bool) : Op := ⟨12,22,2333109 ^^^ s.toNat,11⟩
def stored (a b c : Bool) := 400+1024*a.toNat+64*b.toNat+c.toNat
def Holds (x : Row) (a b c : Bool) := Has x 0 11 (stored a b c)
def live (d p : Bool) := State.mk d true false p

def nor : Mode := 1
def nand : Mode := 41
def mux : Mode := 65
def majority : Mode := 75

theorem tables : ∀a b c : Bool,
    eval nor a b c=(!(a || b || c)) ∧
    eval nand a b c=(!(a && b && c)) ∧
    eval mux a b c=(if a then b else c) ∧
    eval majority a b c=((a && b) || (b && c) || (a && c)) := by decide +kernel

theorem ordered : ∀i : Fin 87,truth i.castSucc<truth i.succ := by decide +kernel

def guardCheck (q : Nat) : Bool := agree (256*8)
  (laneRun 256 (join 256 22 (flat 256 q 22) (free 256 8)) 11) (flat 256 (evolve q 11) 8)

def readCheck (q x y : Nat) : Bool := agree (64*9)
  (laneRun 64 (join 64 22 (flat 64 q 22) (join 64 11 (flat 64 x 11) (free 64 6))) 15)
  (flat 64 y 9)

theorem guarded {q : Nat} (h : guardCheck q=true) (a : Fin 1) (b : Fin 256) :
    (Op.mk 15 22 q 11).guard a.val b.val=true := by
  have u : agree 8 (evolve (join 1 22 q b.val) 11) (evolve q 11)=true :=
    reflect b.isLt (after (append b.isLt (broadcast b.isLt) (choices b.isLt (k:=8))) 11) h
  have z (v : Nat) : join 1 0 a.val v=v := by simp [join,Rule30.Plan.Packed.ones]
  change agree 8 (evolve (join 1 0 a.val (join 1 22 q b.val)) 11)
    (evolve (join 1 0 a.val q) 11)=true
  rwa [z,z]

theorem checked {q x y : Nat} (h : readCheck q x y=true) (b : Fin 64) :
    Relay.test (Op.mk 15 22 q 11) 11 9 x y b.val=true := by
  exact reflect b.isLt (after (append b.isLt (broadcast b.isLt (n:=22) (x:=q))
    (append b.isLt (broadcast b.isLt (n:=11) (x:=x)) (choices b.isLt (k:=6)))) 15) h

theorem safeWrite (s : Bool) : (rebuild s).Safe := by
  have h : ∀x : Bool,∀i : Fin 1,∀j : Fin 4,(rebuild x).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 11≤12;decide,by change 22≤22;decide,h s⟩

theorem writes : ∀d p s : Bool,∀e : Fin 16,
    Relay.test (rebuild s) 9 11 (live d p).word (stored d p s) e.val=true := by
  decide +kernel
end Rule30.ForwardLoom.Braid.Trio
