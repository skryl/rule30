import Rule30.CouplerStationTable

/-! A phase-11 station with one active-low input exactly 41 sites
to its east. All farther sites are unrestricted. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Station

def plate : Nat := 0x6049b8ff16

def Ready (x : Row) (b : Int) := Lower x b 11 ∧ Has x (b+1) 40 plate

def pattern (v : Bool) := plate+2^40*v.toNat

variable {x : Row} {b : Int}

theorem Ready.read (h : Ready x b) {v : Bool} (e : x (b+41)=v) :
    Has x (b+1) 41 (pattern v) := by
  intro i hi
  rw [pattern,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : plate<2^40)]
  split
  · exact h.2 _ (by omega)
  rw [show i=40 by omega,show b+1+↑(40:Nat)=b+41 by omega,e]
  cases v <;> decide

set_option maxRecDepth 4096 in
theorem Ready.send (h : Ready x b) (e : x (b+41)=false) :
    First x b 104 :=
  contact h.1 (show zero.holds x b from ⟨12,by decide,h.read e⟩) sends

set_option maxRecDepth 4096 in
theorem Ready.block (h : Ready x b) (e : x (b+41)=true) :
    Off x b ∧ Locked (run x 74) b 85 :=
  closed h.1 (show one.holds x b from ⟨44,by decide,h.read e⟩) sleepsOnOne

/-- A diagnostic copy retaining every site except the single input. -/
def edit (x : Row) (b : Int) (v : Bool) : Row :=
  fun j => if j=b+41 then v else x j

theorem Ready.editing (h : Ready x b) (v : Bool) :
    Ready (edit x b v) b ∧ edit x b v (b+41)=v := by
  refine ⟨⟨?_,?_⟩,if_pos rfl⟩
  · intro i
    rw [edit,if_neg (by omega),h.1]
  intro i hi
  rw [edit,if_neg (by omega),h.2 _ hi]

theorem Ready.diagnostic (h : Ready x b) :
    First (edit x b false) b 104 ∧ Off (edit x b true) b := by
  have a := h.editing false
  have c := h.editing true
  exact ⟨a.1.send a.2,(c.1.block c.2).1⟩

end Station
end Rule30.Coupler
