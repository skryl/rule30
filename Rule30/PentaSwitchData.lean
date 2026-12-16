import Rule30.PentaLogicData

/-! Sixteen source traces through two successive optional interventions.
All cases start on the same wall. A branch injected on rank two
selects the command that emits the singleton later read on rank five. -/
namespace Rule30.Penta.Switch
open Logic
set_option Elab.async false

def data (p b : Bool) := 7863-644*b.toNat-2*p.toNat
def raw (p b : Bool) := 512*data p b+4
def output (p q : Bool) := p || q

def toggle (v i : Nat) (b : Bool) := if b then v ^^^ 2^i else v

def begin6 (v : Nat) := high (high (high (begin3 v)))

/-- At tick 187 the rank-two cell is 204 sites east of site 6.
After 103 cycles and three ticks, the rank-five cell is 1334 sites
east of site 6. The opening comes 524 cycles and three ticks later. -/
def first (v : Nat) (f : Bool) :=
  toggle (blocks (v <<< 2) 17) 204 f

def second (v : Nat) (g : Bool) :=
  end8 (toggle (begin3 (blocks v 103)) 1334 g)

def measure (v : Nat) (f g : Bool) :=
  (begin6 (blocks (second (first v f) g) 523)).testBit 0

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem case0 : measure (raw false false) false false=true := by
  decide +kernel
private theorem case1 : measure (raw false false) false true=false := by
  decide +kernel
private theorem case2 : measure (raw false false) true false=false := by
  decide +kernel
private theorem case3 : measure (raw false false) true true=true := by
  decide +kernel
private theorem case4 : measure (raw false true) false false=false := by
  decide +kernel
private theorem case5 : measure (raw false true) false true=true := by
  decide +kernel
private theorem case6 : measure (raw false true) true false=true := by
  decide +kernel
private theorem case7 : measure (raw false true) true true=false := by
  decide +kernel
private theorem case8 : measure (raw true false) false false=false := by
  decide +kernel
private theorem case9 : measure (raw true false) false true=true := by
  decide +kernel
private theorem case10 : measure (raw true false) true false=false := by
  decide +kernel
private theorem case11 : measure (raw true false) true true=true := by
  decide +kernel
private theorem case12 : measure (raw true true) false false=false := by
  decide +kernel
private theorem case13 : measure (raw true true) false true=true := by
  decide +kernel
private theorem case14 : measure (raw true true) true false=false := by
  decide +kernel
private theorem case15 : measure (raw true true) true true=true := by
  decide +kernel

theorem certificate (p b f g : Bool) :
    measure (raw p b) f g=(!(output p (b ^^ f) ^^ g)) := by
  cases p <;> cases b <;> cases f <;> cases g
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

end Rule30.Penta.Switch
