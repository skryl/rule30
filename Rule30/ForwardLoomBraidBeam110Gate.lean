import Rule30.ForwardLoomBraidTwin110Feed

/-! Three simultaneous, independently usable cells. One step can
shift the queue or replace the head with a physical Rule 110 value.
The new tail bit is supplied by the command. -/
namespace Rule30.ForwardLoom.Braid.Beam110
open Routing (Op)
open Packet (Has)
open Scan (rule110)

structure Data where
  a : Bool
  b : Bool
  c : Bool

inductive Mode
  | shift | invert | both | nand | rule

def Mode.head (u : Mode) (s : Data) : Bool := match u with
  | .shift => s.b
  | .invert => !s.b
  | .both => s.b && s.c
  | .nand => !(s.b && s.c)
  | .rule => rule110 s.a s.b s.c

def Mode.step (u : Mode) (s : Data) (d : Bool) : Data := ⟨u.head s,s.c,d⟩
def Mode.bits (u : Mode) (d : Bool) : Nat := match u with
  | .shift => if d then 835508683 else 835508680
  | .invert => if d then 994189562 else 994189560
  | .both => if d then 2497793 else 2497794
  | .nand => if d then 2576823 else 2576821
  | .rule => if d then 1034054665 else 1034054666

def op (u : Mode) (d : Bool) : Op := ⟨17,30,u.bits d,15⟩
def stored (s : Data) := 16+2048*s.a.toNat+128*s.b.toNat+2*s.c.toNat
def Holds (x : Row) (s : Data) := Has x 0 12 (stored s)
def producer : Op := ⟨1,1,1,1⟩
def source (u v b c : Bool) := 1974+2048*u.toNat+4096*v.toNat+64*b.toNat+c.toNat
def generated (u v b c : Bool) : Data := ⟨!(u || v),!b,!c⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem safe (u : Mode) (d : Bool) : (op u d).Safe := by
  have h : ∀v : Bool,∀i : Fin 1,∀j : Fin 16,(op u v).guard i.val j.val=true :=
    by cases u <;> decide +kernel
  exact ⟨by change 15≤17;decide,by change 30≤30;decide,h d⟩

theorem table (u : Mode) : ∀a b c d : Bool,∀e : Fin 16,
    Relay.test (op u d) 12 12 (stored ⟨a,b,c⟩)
      (stored (u.step ⟨a,b,c⟩ d)) e.val=true := by
  cases u <;> decide +kernel

theorem safeProducer : producer.Safe := by
  exact ⟨by decide,by decide,by decide +kernel⟩

theorem sourceTable : ∀u v b c : Bool,∀e : Fin 1,
    Relay.test producer 13 12 (source u v b c) (stored (generated u v b c)) e.val=true := by
  decide +kernel

end Rule30.ForwardLoom.Braid.Beam110
