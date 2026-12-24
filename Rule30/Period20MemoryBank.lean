import Rule30.Period20MemoryNand

/-! Launch a trit from a two-bit counter and a west strip that depends only on the upper bit. The low bit occurs once on the initial line. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

/-- Positions −119 to 17, little endian. Every site is a function
of z alone. The last bit is the upper count bit z itself. -/
def strip (z : Bool) : Nat :=
  if z then 0x1065ed5dbf022a29a30cb7910fc710fc710 else 0x65ed15869adf98cea77c710fc710fc710

def westRow (z y : Bool) : Row := fun j =>
  if j< -119 then Ruler.background (j+19)
  else if j=18 then y else (strip z).testBit (j+119).toNat

def input (z y : Bool) := literal (westRow z y) false true 1

def flag (z y : Bool) := !(z && y)
def afterLaunch (z y : Bool) : Row := fun j => frame (input z y) 24 (j-19)

variable (z y : Bool)

theorem begins : Loaded (input z y) false true true.toNat := loaded _ _ _ _

theorem pins : input z y 16=false ∧ input z y 17=z ∧ input z y 18=y := by
  cases z <;> cases y <;> decide +kernel

theorem lone (j : Int) : input z false j≠input z true j ↔ j=18 := by
  by_cases a : j=18
  · rw [a,(pins z false).2.2,(pins z true).2.2]
    simp
  simp [input,literal,westRow,a]

theorem target : frame (input z y) 21 16=flag z y := by
  obtain ⟨s,u,v⟩ := pins z y
  rw [(begins z y).nand,s,u,v,Bool.false_xor]
  rfl

theorem tails (j : Int) :
    (j< -119 → input z y j=Ruler.background (j+19)) ∧
    (50≤j → input z y j=east 0 j) := by
  constructor
  · intro a
    simp [input,literal,westRow,a,show j<19 by omega]
  intro a
  rw [begins z y j (by omega)]
  exact (installation false true 1 j).2 (by unfold pos;omega)

theorem fill : Payload (input z y) 137 (strip z) := by
  intro i l
  change i<137 at l
  rw [input,literal,if_pos (by omega),westRow,if_neg (by omega),if_neg (by omega),
    show ((18:Int)-↑(137:Nat)+↑i+119).toNat=i by omega]

def start : Block :=
  ⟨169,2^137*loadedWord true false true y+strip z%2^137⟩

theorem installed : (start z y).atSite (input z y) (-119) := by
  have h := (begins z y).pack.prepend (fill z y)
  rw [(pins z y).2.2] at h
  exact h

theorem table : ∀u v : Bool,
    let p := (start u v).after 24
    116≤p.width ∧ p.bits%2^100=0xfc710fc710fc710fc710fc710 ∧
      (p.bits >>> 100)%2^16=trit.state (Ruler.pulse (flag u v)) := by decide +kernel

theorem padTable : ∀i : Fin 100,(0xfc710fc710fc710fc710fc710 : Nat).testBit i.val=
    Ruler.background (↑i.val-100) := by decide +kernel

theorem prefixTable : ∀u : Bool,∀i : Fin 48,(strip u).testBit i.val=
    Ruler.background (↑i.val-100) := by decide +kernel

end Bank

end Rule30.Period20.Memory
