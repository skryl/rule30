import Rule30.CyclicScanShuttlePeriod

/-! The four packet values emit 011 or 110 at the same sites, with an
independent second bit distinguished by later sites. The common return
recovers all four pairs. -/
namespace Rule30.CyclicScan.Shuttle.Dual
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

def index (z : Bits) := 2*z.1.toNat+z.2.toNat
def tag (z : Bits) : Five.State := [3,4,1,0][index z]!
def width (z : Bits) := if z.1 || z.2 then 8 else 7
def word (z : Bits) := [126,62,75,163][index z]!
def phase (z : Bits) : Holly.Phase := [7,4,5,8][index z]!
def rise : Op := ⟨18,30,986533194,15⟩
def land : Op := ⟨11,21,239320,11⟩
def position (z : Bits) := Holly.Home.Nine.arrive (phase z)

structure Written (x y : Row) (z : Bits) : Prop where
  base : LeftEq x y
  body : Has x 0 (width z) (word z)

variable {x y : Row} {z : Bits}

theorem Written.bits (h : Written x y z) : x 0=z.1 ∧ x 1=true ∧ x 2=(!z.1) := by
  have c : 3≤width z := by rcases z with ⟨a,b⟩;cases a <;> cases b <;> decide
  have a : x 0=(word z).testBit 0 := (h.body 0 (by omega)).symm
  have b : x 1=(word z).testBit 1 := (h.body 1 (by omega)).symm
  have d : x 2=(word z).testBit 2 := (h.body 2 (by omega)).symm
  rw [a,b,d]
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> decide

def gate : Op := ⟨16,22,3645530,11⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 14000 in
theorem gateTest : ∀a b : Bool, Twin.check gate 8 (width (a,b))
    (Five.packet (tag (a,b))) (word (a,b)) (width (a,b)+2)=true := by decide +kernel

theorem write (h : Five.Held x (socket y) (tag z)) : Written (after x 16 (-6)) y z := by
  refine ⟨western h,?_⟩
  have p : gate.Present x := by
    change Has x (-22) 22 3645530
    intro i l
    rw [h.base _ (by omega),socket,if_neg (by omega),show (-22+↑i+22:Int).toNat=i by omega]
  rw [show after x 16 (-6)=gate.turn x from (Twin.turn gate x (-6) (by decide)).symm]
  have e : gate.width+(8+(width z+2))-2*gate.ticks=width z := by
    change 22+(8+(width z+2))-2*16=width z
    omega
  apply Relay.act (k:=width z+2) p h.data
  · change width z+2*16≤22+(8+(width z+2))
    omega
  exact Twin.tested e (gateTest z.1 z.2)

theorem riseSafe : rise.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)

theorem landSafe : land.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)

theorem landTest : ∀a b : Bool, 11+2*11≤21+(Holly.width (position (a,b))+3) ∧
    ∀j : Fin 8, Relay.test land (Holly.width (position (a,b))) 11
      (Holly.data (position (a,b))) (Trio.stored a b true) j.val=true := by decide +kernel

theorem recover (h : Holly.Held x (land.load y) (position z)) :
    Twin.Station (after x 11 (-10)) y z := by
  obtain ⟨l,g⟩ := readied landSafe h.base
  rw [show after x 11 (-10)=land.turn x from (Twin.turn land x (-10) (by decide)).symm]
  obtain ⟨f,w⟩ := landTest z.1 z.2
  exact ⟨g,Relay.act (k:=3) l h.word f w⟩

end Rule30.CyclicScan.Shuttle.Dual
