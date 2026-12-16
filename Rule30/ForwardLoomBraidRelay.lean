import Rule30.ForwardLoomBraidIntakeFinal

/-! A two-input station with one incoming pin and one recovered data
cell. A read compresses its 15 cells into a nine-cell Braid packet.
A reset then rebuilds the original 15-cell format at the next station. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing (Op)
open Packet (Has)
open Plan.Packed (join)

inductive Mode where
  | nor | either | keep | imply
  deriving DecidableEq,Repr

def Mode.eval : Mode → Bool → Bool → Bool
  | .nor,d,b => !(d || b)
  | .either,d,b => d || b
  | .keep,d,b => d && !b
  | .imply,d,b => !d || b

def readGate : Mode → Op
  | .nor => ⟨17,23,247469,14⟩
  | .either => ⟨17,23,5352435,12⟩
  | .keep => ⟨17,23,4630529,12⟩
  | .imply => ⟨17,23,4631039,12⟩

def rebuild (b : Bool) : Op := ⟨12,22,790516+b.toNat,11⟩
def stored (d b : Bool) := 21010+8192*d.toNat+b.toNat
def Holds (X : Row) (d b : Bool) := Has X 0 15 (stored d b)
def live (d : Bool) := State.mk d true false false
def test (o : Op) (n m u v e : Nat) :=
  Packet.agree m
    (Packet.evolve (join 1 o.width o.bits (join 1 n u e)) o.ticks) v

set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

theorem safeWrite (b : Bool) : (rebuild b).Safe := by
  have h : ∀x : Bool,∀i : Fin 1,∀j : Fin 4,(rebuild x).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 11≤12;decide,by change 22≤22;decide,h b⟩

theorem writes : ∀d b : Bool,∀e : Fin 256,
    test (rebuild b) 9 15 (live d).word (stored d b) e.val=true := by decide +kernel

theorem reads (m : Mode) : ∀d b : Bool,∀e : Fin 32,
    test (readGate m) 15 9 (stored d b) (live (m.eval d b)).word e.val=true := by
  cases m <;> decide +kernel

end Rule30.ForwardLoom.Braid.Relay
