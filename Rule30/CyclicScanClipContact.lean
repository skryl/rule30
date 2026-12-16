import Rule30.CyclicScanShuttlePatch
import Rule30.CyclicScanTwinDirect

/-! A two-mode 17-tick contact. The same sites and dates display the one-hot head and append in both modes. In active mode the generated second bit becomes the new stored payload. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

/-- Logical order is first head, second head. -/
def store (z : Bits) : Bits := (z.2 ^^ (!z.1),z.1)
def split (z : Bits) : Bits := (z.2,z.1 ^^ (!z.2))
theorem unpack (z : Bits) : split (store z)=z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def mode (live : Bool) : Twin.Mode := if live then 5 else 3
def front (live : Bool) := Twin.op (mode live) true
def ready (live : Bool) (x y : Row) (z : Bits) :=
  Twin.Station x ((front live).load y) (store z)
def drive (live : Bool) (z : Bits) :=
  join 1 26 (front live).bits (Trio.stored (store z).1 (store z).2 true)

def letter (a : Bool) := [!a,a,false]
def idle := [false,false,true]
def read (x : Row) := [run x 6 3,run x 8 2,run x 8 (-4)]
def showWord (x : Row) := [run x 8 2,run x 10 0,run x 10 (-2)]

variable {x y : Row} {z : Bits} {live : Bool}

theorem setup (h : ready live x y z) : Has x (-26) 37 (drive live z) := by
  have q : Has x (-26) 26 (front live).bits :=
    (readied (Twin.directSafe (mode live) true) h.1).1
  exact q.append h.2

theorem samples : ∀live a b : Bool,
    let d := drive live (a,b)
    [(evolve d 6).testBit 23,(evolve d 8).testBit 20,(evolve d 8).testBit 14]=
      (if live then letter a else idle) ∧
    [(evolve d 8).testBit 20,(evolve d 10).testBit 16,(evolve d 10).testBit 14]=
      (if live then letter (!a) else idle) := by decide +kernel

theorem displayed (h : ready live x y z) :
    read x=(if live then letter z.1 else idle) ∧
      showWord x=(if live then letter (!z.1) else idle) := by
  have a := (setup h).after (m:=25) 6 (by decide)
  have b := (setup h).after (m:=21) 8 (by decide)
  have c := (setup h).after (m:=17) 10 (by decide)
  have q := samples live z.1 z.2
  dsimp only at q
  rw [a 23 (by decide),b 20 (by decide),b 14 (by decide),c 16 (by decide),c 14 (by decide)] at q
  exact q

def commit (x : Row) := after x 17 (-9)
def raw (live : Bool) (z : Bits) : Bits :=
  (Twin.hi (mode live) (store z).1 (store z).2,Twin.lo (mode live) (store z).2)

theorem ordinary (h : ready live x y z) : Twin.Station (commit x) y (raw live z) :=
  Twin.reversible (m:=mode live) (s:=true) h.1 h.2

theorem separate (z : Bits) : raw true z=(z.2,!z.1) := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> decide

end Rule30.CyclicScan.Clip
