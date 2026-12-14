import Rule30.Crossing.Tail

/-!
The read-write interface on a moving pair of cells. The same two
sites in front coordinates have values (u,v) at the first write and
(u XOR v,v) five ticks later. A subsequent gate sees both the old
data and the result of the second write. Each of the eight choices
of u, v and the second low write leaves a complete next interface.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

inductive Phase where
  | a | b | c
  deriving DecidableEq, Repr

def Phase.next : Phase → Phase
  | .a => .b
  | .b => .c
  | .c => .a

def Phase.word : Phase → Nat
  | .a => 22
  | .b => 6
  | .c => 2663

def Phase.size : Phase → Nat
  | .c => 12
  | _ => 5

def Phase.low : Phase → Bool
  | .c => true
  | _ => false

def Phase.high : Phase → Bool
  | .a => true
  | _ => false

def Phase.input : Phase → Nat
  | .a => 38
  | .b => 22
  | .c => 0x1167

def Phase.width : Phase → Nat
  | .c => 13
  | _ => 6

def Mark (x : Row) (q : Phase) := Has x 0 q.size q.word

def change (x : Row) (u v : Bool) : Row := fun i =>
  if i = 0 then u else if i = 4 then v else x i

def result (u v d : Bool) : Phase :=
  if !u && v then .c else if u && !v && d then .a else .b

def action (u v : Bool) := result u v (u ^^ v)

/-- The two output bits occupy the same positions as the preceding
two register bits. -/
theorem gates (u v d : Bool) :
    (result u v d).low = (!u && v) ∧
    (result u v d).high = (u && !v && d) := by
  cases u <;> cases v <;> cases d <;> decide

def block : Op := ⟨36,52,0x771bb07d48ca3,0⟩
def first : Op := ⟨4,6,29,0⟩
def bridge : Op := ⟨32,46,0x1abe7e94d4e1,0⟩
def write (x : Row) := first.turn x
def launch (x : Row) := bridge.turn x
def after (x : Row) := atSite (front x 27) (-46)

def pair (u v : Bool) := 0x1166+u.toNat+16*v.toNat
def packed (v b e : Bool) :=
  (if v then 34 else 38) + b.toNat + 16*e.toNat

def residual (u v : Bool) : Op := ⟨27,46,
  if u then (if v then 0xd459f73fbc1 else 0x19459f73fbc1)
  else (if v then 0x3b459f73fbc1 else 0x1f459f73fbc1),0⟩

variable {x : Row} {q : Phase} {u v b e : Bool}

theorem write_eq (x : Row) : write x = atSite (front x 4) (-6) := turn_eq x first
theorem launch_eq (x : Row) : launch x = atSite (front x 32) (-46) := turn_eq x bridge
theorem segment (x : Row) : launch (write x) = block.turn x := by
  rw [launch_eq,write_eq,turn_eq,local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x 36 (-6+(-46+i)) = front x 36 (-(52:Int)+i)
  congr 1;omega

theorem parts (x : Row) : after (front x 5) = launch x := by
  rw [after,launch_eq,← combine]

theorem change_same (x : Row) (u v : Bool) : Same x (change x u v) 0 :=
  fun i hi => by rw [change,if_neg (by omega),if_neg (by omega)]

theorem change_self (x : Row) : change x (x 0) (x 4) = x := by
  funext i
  unfold change
  split
  · subst i;rfl
  split
  · subst i;rfl
  rfl

theorem Mark.data (h : Mark x q) : x 0 = q.low ∧ x 4 = q.high := by
  have p := h 0 (by cases q <;> decide)
  have r := h 4 (by cases q <;> decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.zero_add] at p r
  exact ⟨p.symm.trans (by cases q <;> rfl),r.symm.trans (by cases q <;> rfl)⟩
private def cutCycle : List Bool := [false, false, true, true, true, true, true, true, true, true, true, true, true, false]
private def cutHead : List Bool := [true, false]
private def cutLink : List Bool := [false, true, true, true, true, true, true, true, true, true, true, false]
private def head0 : List Bool := [true, false]
private def head1 : List Bool := [false, true]
private def late0 : List Bool := [false, true, false]
private def safe0 : List Bool := [true, true, true, true, true, true, true, true, true]
private def send02 : List Bool := [true, false, true, false, true, true, true, false, true, true, true]
private def safe1 : List Bool := [false, false, true, true, true, true, true, true, false, true, true]
private def send10 : List Bool := [false, true, false, true, true, true, true, true, false, true, true]
private def send12 : List Bool := [true, false, true, false, true, true, true, true, false, true, true]
private def send13 : List Bool := [true, false, true, true, false, false, true, true, true, true, true]
private def send23 : List Bool := [false, true, false, true, true, true, true, false, true, true, true]
private def flip00 : List Bool := [false, true, true, false, true, true, true, true, true, true, true, true]
private def flip01 : List Bool := [false, true, false, true, true, true, true, true, true, true, true, true]
private def flip11 : List Bool := [true, false, false, true, true, true, true, true, true, true, true, true]

theorem safeBlock : Protected block :=
  protects (bs := cutCycle) (by decide) (by decide +kernel)

theorem safeHead : Protected first :=
  protects (bs := cutHead) (by decide) (by decide +kernel)

theorem safeBridge : Protected bridge :=
  protects (bs := cutLink) (by decide) (by decide +kernel)

theorem safeResidual (u v : Bool) : Protected (residual u v) := by
  cases u <;> cases v
  · exact protects (bs:=safe0) (by decide) (by decide +kernel)
  · exact protects (bs:=safe0) (by decide) (by decide +kernel)
  · exact protects (bs:=safe1) (by decide) (by decide +kernel)
  · exact protects (bs:=safe0) (by decide) (by decide +kernel)

theorem command (h : block.Present x) : first.Present x := by
  intro i hi
  change i < 6 at hi
  have e := h (46+i) (by change 46+i<52;omega)
  rw [show -(block.width:Int)+↑(46+i)= -(first.width:Int)+↑i by
      change -(52:Int)+_ = -(6:Int)+_;omega] at e
  rw [← e]
  exact (by decide +kernel : ∀ i : Fin 6,
    first.bits.testBit i.val = block.bits.testBit (46+i.val)) ⟨_,hi⟩

theorem program (h : block.Present x) : bridge.Present (write x) := by
  have p := (sound (w:=46) (z:=bridge.bits) h (bs:=head0) (by decide +kernel)).1
  intro i hi
  rw [write_eq,atSite]
  rw [p i hi]
  congr 1
  change -(52:Int)+_ = -6+(-(46:Int)+_);omega

theorem written (h : first.Present x) (m : Mark x q) :
    Has (write x) 0 q.width q.input := by
  rw [write_eq]
  cases q with
  | a => exact moved h m (bs:=head0) (by decide) (by decide +kernel)
  | b => exact moved h m (bs:=head1) (by decide) (by decide +kernel)
  | c => exact moved h m (bs:=head0) (by decide) (by decide +kernel)

theorem early (h : bridge.Present x) (e : Bool)
    (m : Has x 0 6 (6+16*v.toNat+32*e.toNat)) :
    Mark (launch x) (if v then .c else .b) := by
  rw [launch_eq]
  cases v <;> cases e
  · exact moved h m (bs:=flip00) (by decide) (by decide +kernel)
  · exact moved h m (bs:=flip01) (by decide) (by decide +kernel)
  · exact moved h m (bs:=flip01) (by decide) (by decide +kernel)
  · exact moved h m (bs:=flip11) (by decide) (by decide +kernel)

theorem data {n a : Nat} (h : Has x 0 n a) (large : 4 < n) :
    x 0 = a.testBit 0 ∧ x 4 = a.testBit 4 :=
  ⟨(h 0 (by omega)).symm,(h 4 large).symm⟩

private theorem alter {n a z : Nat} (h : Has x 0 n a)
    (table : ∀ i : Fin n, z.testBit i.val =
      if i.val = 0 then u else if i.val = 4 then v else a.testBit i.val) :
    Has (change x u v) 0 n z := by
  intro i hi
  have eq := table ⟨_,hi⟩
  change z.testBit i = (if i=0 then u else if i=4 then v else a.testBit i) at eq
  rw [eq,h i hi,change]
  simp [show ((i:Int)=0)=(i=0) by apply propext;omega,show ((i:Int)=4)=(i=4) by apply propext;omega]

theorem change_input {s t : Bool} (h : Has x 0 13 (pair s t)) (u v : Bool) :
    Has (change x u v) 0 13 (pair u v) := by
  apply alter h
  cases s <;> cases t <;> cases u <;> cases v <;> decide +kernel

theorem change_early {v e : Bool} (h : Has x 0 6 (6+16*v.toNat+32*e.toNat)) (z : Bool) :
    Has (change x false z) 0 6 (6+16*z.toNat+32*e.toNat) := by
  apply alter h
  cases v <;> cases e <;> cases z <;> decide +kernel

theorem change_output {p q : Bool} (h : Has x 0 6 (packed v p q)) (b e : Bool) :
    Has (change x b e) 0 6 (packed v b e) := by
  apply alter h
  cases v <;> cases p <;> cases q <;> cases b <;> cases e <;> decide +kernel

theorem pair_data (h : Has x 0 13 (pair u v)) : x 0 = u ∧ x 4 = v := by
  obtain ⟨p,q⟩ := data h (by decide)
  rw [p,q]
  cases u <;> cases v <;> decide

theorem packed_data (h : Has x 0 6 (packed v b e)) : x 0 = b ∧ x 4 = e := by
  obtain ⟨p,q⟩ := data h (by decide)
  rw [p,q]
  cases v <;> cases b <;> cases e <;> decide

/-- The first output at site zero is read again as the mode of a
new command. Its incoming marker is 01101. -/
theorem reread (h : Has x 0 13 (pair u false)) :
    Has (front x 1) 0 11 (join 1 6 (28+(!u).toNat) 22) := by
  have p := h.after (m:=11) 1 (by decide)
  have r := p.replace (m:=11) (b:=join 1 6 (28+(!u).toNat) 22)
    (by decide) (by cases u <;> decide +kernel)
  intro i hi
  rw [r i hi,front]
  congr 1;omega

/-- The two updated cells are still on the same two rays after
five ticks, with a now data-dependent control word to their left. -/
theorem second (h : bridge.Present x) (m : Has x 0 13 (pair u v)) :
    (residual u v).Present (front x 5) ∧ Has (front x 5) 0 6 (packed v (u ^^ v) v) := by
  let z := join 1 46 (residual u v).bits (packed v (u ^^ v) v)
  have fixed : Has x (-(bridge.width:Int)+bridge.width) 13 (pair u v) := by
    rw [show -(bridge.width:Int)+bridge.width=0 by omega];exact m
  have p := (sound (w:=46+6) (z:=z) (Has.append h fixed) (bs:=late0)
    (by unfold z;cases u <;> cases v <;> decide +kernel)).1
  obtain ⟨a,c⟩ := p.split
  rw [show -(bridge.width:Int)+↑(46:Nat)=0 by decide] at c
  exact ⟨a,c⟩

private def trace (u v b e : Bool) : List Bool :=
  match u, v, b, e with
  | false, false, false, true => send02
  | true, false, false, false => send10
  | true, false, false, true => send12
  | true, false, true, true => send13
  | false, true, true, false => send10
  | false, true, true, true => send23
  | _, _, _, _ => safe0

theorem last (h : (residual u v).Present x) (m : Has x 0 6 (packed v b e)) :
    Mark (after x) (result u v b) := by
  exact moved h m (bs:=trace u v b e)
    (by cases u <;> cases v <;> cases b <;> cases e <;> decide)
    (by cases u <;> cases v <;> cases b <;> cases e <;> decide +kernel)

theorem gate (h : bridge.Present x) (m : Has x 0 13 (pair u v)) :
    Mark (launch x) (action u v) := by
  obtain ⟨r,s⟩ := second h m
  rw [← parts]
  exact last r s

theorem turned (h : block.Present x) (m : Mark x q) :
    Mark (block.turn x) q.next := by
  have p := written (command h) m
  rw [← segment]
  cases q with
  | a => exact early (v:=false) (program h) true p
  | b => exact early (v:=true) (program h) false p
  | c => exact gate (u:=true) (v:=false) (program h) p

end Rule30.PhaseReader.Memory.Route.Cycle
