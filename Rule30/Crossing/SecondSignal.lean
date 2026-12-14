import Rule30.Crossing.RewritePass

/-!
Two controls arrive at one physical pair. The left control u
participates in the first write. The other control v can change the
second write even when the first packet is identical. Every instruction
has the same 46-cell continuation at the time of the first write.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Double (change)

def command (a b : Bool) : Op := ⟨50,80,
  if a then
    if b then 0x7a486a7fe5fd2def1890 else 0x7a486a7bc341e84e76e4
  else
    if b then 0x7a486a7f85ed0e7b4c75 else 0x7a486a7bb4c2c3b091bb,0⟩

def gate : Op := ⟨35,46,0x2bee760cb4a6,0⟩

def residual (a d : Bool) : Op := ⟨27,46,
  if a then
    if d then 0xfe2877eaf3 else 0x3bfe2877eaf3
  else
    if d then 0x2bfe2877eaf3 else 0x37fe2877eaf3,0⟩

def len (u : Bool) := if u then 20 else 18
def tag (a d u v : Bool) :=
  (if u then (if v then 0x3e0ae else 0xee0ae) else 0x1a46e) + a.toNat + 16*d.toNat

def Mark (x : Row) (a d u v : Bool) :=
  gate.Present x ∧ Has x 0 (len u) (tag a d u v)

def preload (x : Row) := atSite x (-34)
def first (x : Row) := atSite (front x 15) (-34)
def second (x : Row) := front x 8
def finish (x : Row) := atSite (front x 27) (-46)

theorem safe (a b : Bool) : Protected (command a b) :=
  protects (bs:=[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false])
    (by rfl) (by cases a <;> cases b <;> decide +kernel)

theorem protectedGate : Protected gate :=
  protects (bs:=[true,true,true,true,true,true,false,true,true,true,true,true,false])
    (by decide) (by decide +kernel)

variable {x : Row} {a b d u v : Bool}

theorem loaded (cmd : (command a b).Present x) : Switch.bank (preload x) a b := by
  have h : Has x (-34) 6 ((command a b).bits >>> 46) := by
    intro i hi
    rw [Nat.testBit_shiftRight,cmd _ (by change _<80;omega)]
    congr 1;change -(80:Int)+_ = _;omega
  have z := h.replace (m:=6) (b:=Switch.packet a b) (by decide)
    (by cases a <;> cases b <;> decide +kernel)
  intro i hi
  simpa [preload,atSite] using z i hi

theorem arrived (cmd : (command a b).Present x) (h : Switch.bank x u v) :
    Mark (first x) (!a) (b ^^ u) u v := by
  have z : Has x (-80) (80+6) (join 1 80 (command a b).bits (Switch.packet u v)) :=
    Has.append cmd (by rw [show -(80:Int)+↑(80:Nat)=0 by omega];exact h)
  have p := (sound (w:=46+len u)
    (z:=join 1 46 gate.bits (tag (!a) (b ^^ u) u v)) z
    (bs:=[true,true,true,true,true])
    (by cases a <;> cases b <;> cases u <;> cases v <;> decide +kernel)).1
  rw [show elapsed [true,true,true,true,true]=15 by decide] at p
  obtain ⟨r,s⟩ := p.split
  constructor
  · intro i hi
    rw [r _ hi,first,atSite]
    congr 1;change _ = -34+(-(46:Int)+_);omega
  intro i hi
  rw [s _ hi,first,atSite]
  congr 1;omega

theorem Mark.packet (h : Mark x a d u v) : Switch.bank x a d :=
  h.2.replace (by cases u <;> decide)
    (by cases a <;> cases d <;> cases u <;> cases v <;> decide +kernel)

theorem Mark.edit (h : Mark x a d u v) (l r : Bool) :
    Mark (change x l r) (a ^^ l) (d ^^ r) u v := by
  have t : ∀ a d u v l r : Bool, ∀ j : Fin 20,
      (tag (a ^^ l) (d ^^ r) u v).testBit j.val =
      ((tag a d u v).testBit j.val ^^ (decide (j.val=0) && l) ^^
        (decide (j.val=4) && r)) := by decide +kernel
  refine ⟨Op.Present.other h.1 (fun i hi => (Double.same x l r i hi).symm),?_⟩
  intro i hi
  rw [change,Switch.tap,Switch.tap,t _ _ _ _ _ _ ⟨i,by unfold len at hi;split at hi <;> omega⟩,
    h.2 _ hi]
  simp [show ((i:Int)=0) ↔ i=0 by omega,show ((i:Int)=4) ↔ i=4 by omega]

theorem Mark.present (h : Mark x a d u v) : (residual a d).Present (second x) := by
  have z : Has x (-46) (46+len u) (join 1 46 gate.bits (tag a d u v)) :=
    Has.append h.1 (by rw [show -(46:Int)+↑(46:Nat)=0 by omega];exact h.2)
  have p := (z.after (m:=46) 8 (by unfold len;split <;> decide)).replace
    (m:=46) (b:=(residual a d).bits) (by decide)
    (by cases a <;> cases d <;> cases u <;> cases v <;> decide +kernel)
  intro i hi
  rw [p _ hi,second,front]
  congr 1;change _= -(46:Int)+_+_;omega

private theorem localTable : ∀ a d u v : Bool, ∀ z : Fin 16,
    agree 6 (evolve (join 1 (len u) (tag a d u v) z.val) 8)
      (Switch.packet (a ^^ d) (d ^^ (u && v))) = true := by decide +kernel

theorem Mark.next (h : Mark x a d u v) :
    Switch.bank (second x) (a ^^ d) (d ^^ (u && v)) := by
  let f (i : Nat) := x (0+↑(len u)+i)
  have more : Has x (0+↑(len u)) 4 (pack f 4) := by
    intro i hi
    simp [pack_bit,hi,f]
  have z := h.2.append more
  have p := (z.after (m:=6) 8 (by cases u <;> decide)).replace (m:=6)
    (b:=Switch.packet (a ^^ d) (d ^^ (u && v))) (by decide)
    (localTable a d u v ⟨_,pack_lt f 4⟩)
  intro i hi
  rw [p _ hi,second,front]
  congr 1;omega

end Rule30.PhaseReader.Memory.Route.Waves
