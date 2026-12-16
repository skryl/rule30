import Rule30.ForwardLoomBraidBell110DockLiteral

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Gate
open Rule30.Packet (Has agree)
open Pulse110 (Phase stored)
open Routing.Op (LeftEq readied)

open Plan.Packed (join)
open Bell110 (send receive tailBlock block)
open Trio (laneRun flat reflect after append broadcast)

/-- The stop pins are at sites 1 and 2. Both enable pins must be high. -/
def packet (a b c e : Bool) := 16+2*a.toNat+4*b.toNat+32*c.toNat+128*e.toNat
def value (a b c e : Bool) := (!a) && (!b) && c && e
def program := send.load (receive.load (carry previous (supply latch 0)))
def Loaded (x : Row) (a b c e : Bool) :=
  LeftEq x program ∧ Has x 0 8 (packet a b c e)

def check (x y b : Nat) := agree (256*9)
  (laneRun 256 (join 256 26 (flat 256 send.bits 26)
    (join 256 8 (flat 256 x 8) (tailBlock 1 b))) 17) (flat 256 y 9)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem inputs : ∀a b c e : Bool,
    let z := packet a b c e
    z.testBit 1=a ∧ z.testBit 2=b ∧ z.testBit 5=c ∧ z.testBit 7=e := by decide +kernel

theorem table : ∀a b c e : Bool,∀r : Fin 2,
    check (packet a b c e) (256*(value a b c e).toNat) r.val=true := by decide +kernel

theorem masked (a b c e : Bool) (r : Fin 512) :
    Relay.test send 8 9 (packet a b c e) (256*(value a b c e).toNat) r.val=true := by
  have h : r.val%256<256 := by omega
  exact reflect h (after (append h (broadcast h (n:=26) (x:=send.bits))
    (append h (broadcast h (n:=8) (x:=packet a b c e)) (block 1 r.val))) 17)
    (table a b c e ⟨r.val/256,by omega⟩)

variable {x : Row} {a b c e : Bool}

theorem Loaded.bits (h : Loaded x a b c e) :
    x 1=a ∧ x 2=b ∧ x 5=c ∧ x 7=e := by
  obtain ⟨u,v,w,r⟩ := inputs a b c e
  exact ⟨(h.2 1 (by decide)).symm.trans u,(h.2 2 (by decide)).symm.trans v,
    (h.2 5 (by decide)).symm.trans w,(h.2 7 (by decide)).symm.trans r⟩

theorem Loaded.write (h : Loaded x a b c e) : Raw (run x 17) (value a b c e) := by
  obtain ⟨cmd,t⟩ := readied Bell110.safeSend
    (y:=receive.load (carry previous (supply latch 0))) h.1
  have g := Relay.act (m:=9) (k:=9) cmd h.2 (by decide) (masked a b c e)
  have q : send.turn x=view (run x 17) (-9) := by
    funext i
    change run x 17 (i+17-26)=run x 17 (-9+i)
    congr 1
    omega
  rw [q] at g t
  refine ⟨⟨t,?_⟩,?_⟩
  · intro i l
    have p : ∀v : Bool,∀j : Fin 8,(256*v.toNat).testBit j.val=(0:Nat).testBit j.val :=
      by decide
    exact (p _ ⟨i,l⟩).symm.trans (g i (by omega))
  exact (g 8 (by decide)).symm.trans
    ((by decide : ∀v : Bool,(256*v.toNat).testBit 8=v) _)

end Rule30.ForwardLoom.Braid.Bell110Dock.Gate
