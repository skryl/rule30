import Rule30.TwoSixTileStep

/-!
Four programmable cones. Each has four independent input sites, a
literal answer at offset 11 on tick 1, and the selected bit at
offset 8 on tick 8. Substituting either value at that one site
changes the action to the one selected by the substitute.
-/
namespace Rule30.Two.Six.Cell
open Packet

structure Part where
  k : Fin 4
  x : Bool
  y : Bool
  z : Bool
  w : Bool
  deriving Repr

def Part.word (c : Part) : Nat :=
  let a := c.x.toNat
  let b := c.y.toNat
  let d := c.z.toNat
  let e := c.w.toNat
  match c.k.val with
  | 0 => 124546+4096*a+64*b+8*d+256*e
  | 1 => 124551+4096*a+16*b+64*d+256*e
  | 2 => 104992+1024*a+8*b+16384*d+256*e
  | _ => 124452+4096*a+2048*b+256*d+64*e

def Part.flag (c : Part) : Bool :=
  if c.k.val=3 then !(c.x || c.y) else !c.x

def Part.output (c : Part) (b : Bool) : Bool :=
  match c.k.val with
  | 0 => if b then c.y ^^ c.z else c.w
  | 1 => if b then (if c.y then !(c.z || c.w) else c.w) else c.z
  | 2 => if b then c.y && (c.z || c.w) else c.w
  | _ => if b then c.z else c.w

def Part.after (c : Part) (b : Bool) :=
  (evolve c.word 1) ^^^ (if b=c.flag then 0 else 1024)

private theorem table (k : Fin 4) (x y z w b : Bool) :
    let c : Part := ⟨k,x,y,z,w⟩
    (evolve c.word 1).testBit 10=c.flag ∧
      (evolve (c.after b) 7).testBit 0=c.output b := by
  decide +revert +kernel

variable {c : Part} {r s : Row} {o : Int} {b : Bool}

def Holds (r : Row) (o : Int) (c : Part) := Has r o 17 c.word

def Set (r s : Row) (o : Int) (b : Bool) :=
  ∀ i : Nat, i<15 → s (o+1+i)=(if i=10 then b else run r 1 (o+1+i))

theorem signal (h : Holds r o c) : run r 1 (o+11)=c.flag := by
  have a := Has.after (m:=15) h 1 (by decide) 10 (by decide)
  rw [show o+11=o+↑(1:Nat)+↑(10:Nat) by omega,← a]
  exact (table c.k c.x c.y c.z c.w false).1

theorem forced (h : Holds r o c) (a : Set r s o b) :
    run s 7 (o+8)=c.output b := by
  have e : Has s (o+1) 15 (c.after b) := by
    intro i l
    rw [a i l,Part.after,Nat.testBit_xor,Has.after (m:=15) h 1 (by decide) i l]
    by_cases y : i=10
    · subst i
      rw [if_pos rfl,show o+↑(1:Nat)+↑(10:Nat)=o+11 by omega,signal h]
      cases b <;> cases c.flag <;> decide
    rw [if_neg y]
    split
    · simp
    · rw [show 1024=2^10 by decide,Nat.testBit_two_pow]
      simp [y,Ne.symm y]
  have g := e.after (m:=1) 7 (by decide) 0 (by decide)
  rw [show o+8=o+1+↑(7:Nat)+↑(0:Nat) by omega,← g]
  exact (table c.k c.x c.y c.z c.w b).2

theorem normal (h : Holds r o c) : Set r (run r 1) o c.flag := by
  intro i _
  split
  · subst i;rw [show o+1+↑(10:Nat)=o+11 by omega,signal h]
  · rfl

theorem output (h : Holds r o c) : run r 8 (o+8)=c.output c.flag := by
  rw [show 8=1+7 by decide,run_add]
  exact forced h (normal h)

end Rule30.Two.Six.Cell
