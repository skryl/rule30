import Rule30.PentaTollStationCard

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Two.Feedback
open Five (Held State packet)
open Station (Mode Card)
set_option Elab.async false
variable {x y z : Row} {q b r u : Bool}

/-- The landing reveals the two bits on adjacent raw sites. -/
def address (q b : Bool) : Five.State := Mode.report.addr (q,b)

theorem read (h : Held x y (address q b)) :
    x 4=b ∧ x 5=q ∧ x 2=(!b) := by
  have i : x 4=(Five.packet (address q b)).testBit 4 := (h.data 4 (by decide)).symm
  have j : x 5=(Five.packet (address q b)).testBit 5 := (h.data 5 (by decide)).symm
  have k : x 2=(Five.packet (address q b)).testBit 2 := (h.data 2 (by decide)).symm
  rw [i,j,k]
  cases q <;> cases b <;> decide +kernel

def change (u q b : Bool) : Bool := q ^^ (u && b)
def send (q : Bool) : Five.State := if q then 4 else 0
def card (u : Bool) : Card :=
  ⟨Mode.report, fun p => send (change u p.1 p.2),false⟩

theorem dispatch (u q b : Bool) :
    Carries (card u).slot (address q b) (send (change u q b)) :=
  (card u).carries (q,b)


theorem agreement {s : Five.State} (a : Held x z s) (d : Held y z s)
    (i : Int) (h : i<8) : x i=y i := by
  by_cases k : i<0
  · exact (a.base i k).trans (d.base i k).symm
  have l : i.toNat<8 := by omega
  have e := (a.data i.toNat l).symm.trans (d.data i.toNat l)
  rwa [show (0:Int)+↑i.toNat=i by omega] at e

/-- Storing the control alone erases the data difference on an entire
half-line, including every protected cell of the 8-bit launch packet. -/
theorem erased (a : Held x ((card false).slot.load z) (address q b))
    (d : Held y ((card false).slot.load z) (address q r)) :
    ∀i : Int, i < -4699 → run x 10205 i=run y 10205 i := by
  intro i h
  have c : ∀w, change false q w=q := by intro w;cases q <;> rfl
  have e := dispatch false q b a
  have f := dispatch false q r d
  rw [c] at e f
  have g := agreement e f (i+4707) (by omega)
  rwa [coordinate,coordinate,show (-4707:Int)+(i+4707)=i by omega] at g

end Rule30.Penta.Toll.EyeLatch
