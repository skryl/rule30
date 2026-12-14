import Rule30.QuickLibraryCourierSettle

/-!
A single choice of four observation times for each steering bit and
spatial residue. Neither the payload nor the three data inputs enter
this table. The kernel evaluates the full input cone on all 416 cases.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

structure Script where
  beginAt : Nat
  writeAt : Nat
  readAt : Nat
  closeAt : Nat
  invert : Bool
  sign : Bool

def script (d : Distance) (q : Bool) : Script :=
  match q,d.val with
  | false,0 => ⟨3,28,42,144,true,true⟩
  | false,1 => ⟨3,61,87,99,false,true⟩
  | false,2 => ⟨0,71,77,160,false,true⟩
  | false,3 => ⟨4,27,49,59,true,false⟩
  | false,4 => ⟨0,23,37,87,true,false⟩
  | false,5 => ⟨8,66,78,93,false,true⟩
  | false,6 => ⟨5,47,51,56,true,true⟩
  | false,7 => ⟨5,18,32,34,true,false⟩
  | false,8 => ⟨0,23,29,33,true,false⟩
  | false,9 => ⟨7,58,74,102,true,false⟩
  | false,10 => ⟨2,51,65,73,true,false⟩
  | false,11 => ⟨4,19,25,53,true,false⟩
  | false,_ => ⟨5,19,25,104,true,true⟩
  | true,0 => ⟨2,21,29,40,true,true⟩
  | true,1 => ⟨3,14,40,61,true,true⟩
  | true,2 => ⟨1,19,45,111,false,true⟩
  | true,3 => ⟨10,83,87,90,true,true⟩
  | true,4 => ⟨4,53,65,76,true,false⟩
  | true,5 => ⟨8,23,71,74,true,false⟩
  | true,6 => ⟨8,115,125,132,true,false⟩
  | true,7 => ⟨4,20,48,73,false,false⟩
  | true,8 => ⟨12,40,64,120,true,false⟩
  | true,9 => ⟨14,88,92,138,true,true⟩
  | true,10 => ⟨12,29,33,41,false,true⟩
  | true,11 => ⟨1,36,82,85,true,false⟩
  | true,_ => ⟨3,20,26,51,false,true⟩

theorem chronology (d : Distance) (q : Bool) :
    let a := script d q
    a.beginAt≤delay d q ∧ delay d q<a.writeAt ∧ a.writeAt<a.readAt ∧
      a.readAt<a.closeAt ∧ a.closeAt≤160 := by
  decide +revert +kernel

def record (v : Bool) (x : Bits) : Bool := if v then x.1 else x.2.1

def Implements (a : Script) (b : Bool) (x w y z : Bits) : Prop :=
  let v := b ^^ a.invert
  w.1=(x.1 ^^ v) ∧ w.2.1=(x.2.1 ^^ (!v)) ∧
  y.2.2=(w.2.2 ^^ record v w ^^ a.sign) ∧
  z.1=x.1 ∧ z.2.1=x.2.1

def scene (d : Distance) (q b : Bool) (u : Nat) :=
  join 1 3 u (longWord q b >>> (17-d.val))

def sample (z t : Nat) : Bits :=
  let p := Packet.evolve z t
  (p.testBit 2,p.testBit 1,p.testBit 0)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 15000 in
theorem exhaust (d : Distance) (q b : Bool) (u : Fin 8) :
    let a := script d q
    let z := scene d q b u.val
    Implements a b (sample z a.beginAt) (sample z a.writeAt)
      (sample z a.readAt) (sample z a.closeAt) := by
  dsimp only [Implements]
  cases q <;> cases b <;> decide +revert +kernel

end Rule30.Quick.Seven.Library.Courier
