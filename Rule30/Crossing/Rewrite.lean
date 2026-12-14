import Rule30.Crossing.Reload

/-!
The first write leaves the high datum d in a packet with low datum a.
Eight ticks later the same two rays contain a XOR d and d. Both data
at this second write may be changed independently. The next sender
receives NAND of the new low bit and the first high bit.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)

def rest (a d : Bool) : Op := ⟨27,46,
  if d then (if a then 0xe7718c0f749 else 0x218718c0f749)
  else (if a then 0x34b718c0f749 else 0x38c718c0f749),0⟩

def change (x : Row) (a b : Bool) := tap (tap x 0 a) 4 b
def nand (a b : Bool) := !(a && b)

variable {x : Row} {a b c d e k : Bool}

theorem same (x : Row) (a b : Bool) : Same x (change x a b) 0 := by
  intro i hi
  simp [change,tap,show i ≠ 0 by omega,show i ≠ 4 by omega]

theorem unchanged (x : Row) : change x false false = x := by
  funext i;simp [change,tap]

theorem rewrite (h : Switch.bank x c d) (u v : Bool) :
    Switch.bank (change x u v) (c ^^ u) (d ^^ v) := by
  have t : ∀ a b e f : Bool, ∀ j : Fin 6,
      (Switch.packet (a ^^ e) (b ^^ f)).testBit j.val =
      ((Switch.packet a b).testBit j.val ^^ (decide (j.val=0) && e) ^^
        (decide (j.val=4) && f)) := by decide +kernel
  intro i hi
  rw [change,tap,tap,t _ _ _ _ ⟨i,hi⟩,h _ hi]
  simp [show ((i:Int)=0) ↔ i=0 by omega,show ((i:Int)=4) ↔ i=4 by omega]

theorem Mark.edit (h : Mark x a d k) (u v : Bool) :
    Mark (change x u v) (a ^^ u) (d ^^ v) k := by
  have t : ∀ i j r e f : Bool, ∀ z : Fin 15,
      (tag (i ^^ e) (j ^^ f) r).testBit z.val =
      ((tag i j r).testBit z.val ^^ (decide (z.val=0) && e) ^^
        (decide (z.val=4) && f)) := by decide +kernel
  refine ⟨Op.Present.other h.1 (fun i hi => (same x u v i hi).symm),?_⟩
  intro i hi
  rw [change,tap,tap,t _ _ _ _ _ ⟨i,hi⟩,h.2 _ hi]
  simp [show ((i:Int)=0) ↔ i=0 by omega,show ((i:Int)=4) ↔ i=4 by omega]

theorem Mark.packet (h : Mark x a d k) : Switch.bank x a d :=
  h.2.replace (by decide) (by cases a <;> cases d <;> cases k <;> decide +kernel)

private def early (k : Bool) : List Bool :=
  if k then [false,true,true,false] else [true,false,true,false]

theorem Mark.present (h : Mark x a d k) : (rest a d).Present (second x) := by
  have z : Has x (-46) (46+15) (join 1 46 gate.bits (tag a d k)) :=
    Has.append h.1 (by rw [show -(46:Int)+↑(46:Nat)=0 by omega];exact h.2)
  have p := (sound (w:=46) (z:=(rest a d).bits) z (bs:=early k)
    (by cases a <;> cases d <;> cases k <;> decide +kernel)).1
  rw [show elapsed (early k)=8 by cases k <;> decide] at p
  exact p

set_option maxHeartbeats 5000000 in
private theorem localTable : ∀ a d k : Bool, ∀ z : Fin 128,
    agree 6 (evolve (join 1 15 (tag a d k) z.val) 8)
      (Switch.packet (a ^^ d) d) = true := by decide +kernel

theorem Mark.next (h : Mark x a d k) : Switch.bank (second x) (a ^^ d) d := by
  let f (i : Nat) := x (0+↑(15:Nat)+i)
  have more : Has x (0+↑(15:Nat)) 7 (pack f 7) := by
    intro i hi
    simp [pack_bit,hi,f]
  have z := h.2.append more
  have p := (z.after (m:=6) 8 (by decide)).replace (m:=6)
    (b:=Switch.packet (a ^^ d) d) (by decide) (localTable a d k ⟨_,pack_lt f 7⟩)
  intro i hi
  rw [p _ hi,second,front]
  congr 1;omega

private def guardCuts (a d : Bool) : List Bool :=
  if !a && !d then [true,true,true,true,false,false,true,true,false,true,true]
  else [true,true,true,true,true,true,true,true,true]

private def emitCuts (a d c e : Bool) : List Bool :=
  if a then
    if d then
      if c then
        if e then
          [false,false,true,true,true,true,true,true,true,false,true]
        else
          [true,false,false,true,true,true,true,true,true,false,true]
      else
        if e then
          [false,true,true,true,true,false,true,true,true,true,false]
        else
          [true,false,true,false,true,true,true,true,true,true,false]
    else
      if c then
        if e then
          [false,false,true,true,true,true,true,true,false,true,true]
        else
          [true,true,true,true,true,true,true,true,true]
      else
        if e then
          [true,false,false,true,true,true,true,true,true,true,false]
        else
          [true,true,true,true,false,true,true,true,true,false,false]
  else
    if d then
      if c then
        [true,true,true,true,true,true,true,true,true]
      else
        if e then
          [true,true,false,true,true,true,false,true,true,true,false]
        else
          [true,true,true,false,true,true,false,true,true,true,false]
    else
      [true,true,true,true,true,true,true,true,true]

theorem guard (a d : Bool) : Protected (rest a d) :=
  protects (bs:=guardCuts a d) (by cases a <;> cases d <;> decide)
    (by cases a <;> cases d <;> decide +kernel)

theorem finish_gate (cmd : (rest a d).Present x) (h : Switch.bank x c e) :
    Switch.bank (finish x) false (nand c d) :=
  moved cmd h (bs:=emitCuts a d c e) (by cases a <;> cases d <;> cases c <;> cases e <;> decide)
    (by cases a <;> cases d <;> cases c <;> cases e <;> decide +kernel)

end Rule30.PhaseReader.Memory.Route.Double
