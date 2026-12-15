import Rule30.TwoSixValveDualPulseLast

/-!
Through the final sweep the older record and the new alarm lie
east of both low-digit predicates. The last alignment detector
lies west of them. A finite region of causal independence opens
between the two on every sufficiently late decision.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Ray (Table Label)
open Track (Line Port Found First Listen Machine)
variable {m : Nat}

def index (p : Table m) (v : Machine m) :=
  offset v+if Ray.selects (p v.pc) then 0 else 2

def zeroWire (X : History) (p : Table m) (v : Machine m) (z : Line) :=
  let b := X v.port.now (z.sites (index p v))
  if Ray.selects (p v.pc) then b else !b

def command (X : History) (p : Table m) (v : Machine m) (z : Line) :=
  choose v.pc (p v.pc) (zeroWire X p v z)

def altered (s : Board) (p : Table m) (v : Machine m) (z : Line) (d : Nat) :=
  edit s (v.port.now-d) (z.sites (index p v))

def conditional (op : Instr (Label m)) :=
  ∃ a b, op=.decX a b ∨ op=.decY a b

variable {s : Board} {b : Port} {z : Line} {p : Table m}
variable {v : Machine m} {lag value d i : Nat} {a : Log.Entry m}

theorem ordinary (s : Board) (p : Table m) (v : Machine m) (z : Line) :
    command (actual s) p v z=branch s v z p := rfl

theorem inverse (s : Board) (p : Table m) (v : Machine m) (z : Line) (d : Nat) :
    zeroWire (altered s p v z d) p v z= !(zeroWire (actual s) p v z) := by
  have h : altered s p v z d v.port.now (z.sites (index p v))≠
      actual s v.port.now (z.sites (index p v)) := (east (Nat.sub_le _ d)).1
  have e : ∀ a b c : Bool, a≠b → (if c then a else !a)= !(if c then b else !b) := by decide
  exact e _ _ _ h

theorem changed (s : Board) (z : Line) (d : Nat) (h : conditional (p v.pc)) :
    (command (altered s p v z d) p v z).2≠(branch s v z p).2 := by
  rw [←ordinary,command,command,inverse]
  obtain ⟨_,_,e|e⟩ := h <;> rw [e] <;> cases zeroWire (actual s) p v z <;> simp [choose]

theorem aperture (g : Encodes s v a) (y : Last s v.port b z lag value)
    (p : Table m) (e : 2*d+5<3*v.digits) : 2*d+index p v<b.width := by
  have k := layout g
  have l := y.width
  unfold index
  split <;> omega

theorem kept (h : Calibrated s) (g : Encodes s v a) (r : Listen s v.port z)
    (p : Table m) (d : Nat) (l : i<index p v) :
    altered s p v z d v.port.now (z.sites i)=actual s v.port.now (z.sites i) := by
  apply (east (Nat.sub_le _ d)).2
  have t := g.extent
  have e : index p v≤offset v+2 := by unfold index;split <;> omega
  rw [r.1.taps h (by omega),r.1.taps h (by omega)]
  exact h.rays.earlier l

theorem alarm (h : Calibrated s) (g : Encodes s v a) (r : Listen s v.port z)
    (p : Table m) (d : Nat) (l : 0<v.first) :
    let i := Log.address (Ray.ROM.length m) (v.first-(m+2))
    altered s p v z d v.port.now (z.sites i)=Track.raw s z v.port.now i := by
  apply kept h g r
  unfold index offset Log.address
  omega

end Rule30.Two.Six.Valve.Dual.Pulse
