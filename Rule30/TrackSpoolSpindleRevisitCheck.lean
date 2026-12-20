import Rule30.TrackSpoolSpindleRevisit

/-!
The control c has a single raw loading site. At age 1132 it appears
as another literal X byte in the adjacent slot. The result is a raw
bit two ticks before it becomes an entire X byte at the original port.
-/
namespace Rule30.TrackSpool.Spindle.Revisit
open HiddenTile.Cascade (change)
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000
set_option Elab.async false

def seed (a c : Bool) := 256*(0x54fa+0x2000*c.toNat)+letter a
def update (a c : Bool) := a ^^ (!c)
def word (a c : Bool) := layer (seed a c)
def control (a c : Bool) := word a c 1
def answer (a c : Bool) := word a c 1534

theorem casesAll : ∀a c : Bool,
    seed a c<2^23 ∧ seed a c%256=letter a ∧ (seed a c).testBit 21=c ∧
    (control a c).testBit 21=(!c) ∧
    ((word a c 1132 >>> 8)%256=letter c) ∧
    (answer a c).testBit 7=update a c ∧
    word a c 1536=seed (update a c) c := by
  decide +kernel

theorem editControl : ∀a c d : Bool,change (control a c) 21 (!d)=control a d := by
  decide +kernel

theorem editAnswer : ∀a c d : Bool,
    change (answer a c) 7 (update d c)=answer d c := by
  decide +kernel

end Rule30.TrackSpool.Spindle.Revisit
