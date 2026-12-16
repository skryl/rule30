/-! Eight source-only traces plus eight interventions. Each step
keeps every site from 6 eastward. The fixed drive at 5 is
01111111101, repeated. Chunking by 11 keeps kernel checks small. -/
namespace Rule30.Penta.Logic
set_option Elab.async false

/-- Mode 0 selects a tag table that halts on unequal inputs.
Mode 1 selects a tag table that halts unless both inputs are high. -/
def output (p a b : Bool) := if p then a && b else !(a ^^ b)
def data (p a b : Bool) := 4192+12*p.toNat+512*a.toNat+256*b.toNat
def raw (p a b : Bool) := 512*data p a b+35

def low (v : Nat) := (v <<< 1) ^^^ (v ||| v >>> 1)
def high (v : Nat) := ((v <<< 1) ||| 1) ^^^ (v ||| v >>> 1)

def begin3 (v : Nat) := high (high (low v))
def end8 (v : Nat) := high (low (high (high (high (high (high (high v)))))))
def begin8 (v : Nat) := high (high (high (high (high (begin3 v)))))
def eleven (v : Nat) := end8 (begin3 v)
def blocks (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => eleven (blocks v n)

/-- Tick 1312 is three ticks into cycle 119. Tick 6872 is eight
ticks into cycle 624. Site 1329 is bit 1323 of the packed row. -/
def measure (w : Nat) (edit : Bool) :=
  let u := begin3 (blocks (w <<< 2) 119)
  let z := if edit then u ^^^ 2^1323 else u
  (begin8 (blocks (end8 z) 504)).testBit 0

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem case0 : measure (raw false false false) false=false := by
  decide +kernel
private theorem case1 : measure (raw false false false) true=true := by
  decide +kernel
private theorem case2 : measure (raw false false true) false=true := by
  decide +kernel
private theorem case3 : measure (raw false false true) true=false := by
  decide +kernel
private theorem case4 : measure (raw false true false) false=true := by
  decide +kernel
private theorem case5 : measure (raw false true false) true=false := by
  decide +kernel
private theorem case6 : measure (raw false true true) false=false := by
  decide +kernel
private theorem case7 : measure (raw false true true) true=true := by
  decide +kernel
private theorem case8 : measure (raw true false false) false=true := by
  decide +kernel
private theorem case9 : measure (raw true false false) true=false := by
  decide +kernel
private theorem case10 : measure (raw true false true) false=true := by
  decide +kernel
private theorem case11 : measure (raw true false true) true=false := by
  decide +kernel
private theorem case12 : measure (raw true true false) false=true := by
  decide +kernel
private theorem case13 : measure (raw true true false) true=false := by
  decide +kernel
private theorem case14 : measure (raw true true true) false=false := by
  decide +kernel
private theorem case15 : measure (raw true true true) true=true := by
  decide +kernel

theorem certificate (p a b edit : Bool) : measure (raw p a b) edit=((!output p a b) ^^ edit) := by
  cases p <;> cases a <;> cases b <;> cases edit
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15

end Rule30.Penta.Logic
