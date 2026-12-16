import Rule30.QueueDialQuintResult

/-! A 20-cell command puts the first register bit on the early pin and the inverted second bit at relative site two. The next two commands consume 18 and 19 sites. -/
namespace Rule30.Penta.Dial.Seesaw
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed


def spread : Op := ⟨13,20,356242,10⟩
def gate : Op := ⟨13,18,94211,9⟩
def close := Dense.cmd 140453
def connector (y : Row) := gate.load (close.load y)
def deck (y : Row) := spread.load (connector y)
def width (a b : Bool) : Nat := if a then (if b then 10 else 9) else (if b then 13 else 10)
def input (a b : Bool) := join 1 20 spread.bits (Five.packet (Quint.encode a b))
def exposed (a b : Bool) := evolve (input a b) 13
def proof (a b : Bool) := Stride.parse (if !a && b then "31333" else "13333")

theorem firstSafe : spread.Safe := by constructor <;> decide +kernel
theorem secondSafe : gate.Safe := by constructor <;> decide +kernel
theorem thirdSafe : close.Safe := Dense.shielded (by decide +kernel)

theorem large (a b : Bool) : 9≤width a b := by decide +revert
theorem verified (a b : Bool) :
    elapsed (proof a b)=13 ∧ checkSteps (exposed a b) (width a b) 28 (input a b) (proof a b)=true :=
  by decide +revert +kernel

structure Contact (x y : Row) (a b : Bool) : Prop where
  later : LeftEq x (connector y)
  held : Has x 0 (width a b) (exposed a b)

theorem openPin (h : Held x (deck y) (Quint.encode a b)) : Contact (spread.turn x) y a b := by
  obtain ⟨v,k⟩ := readied firstSafe h.base
  have u : Has x (-20) 20 spread.bits := v
  have f := Stride.sound (u.append (m:=8) (b:=Five.packet (Quint.encode a b)) h.data) (verified a b).2
  rw [(verified a b).1] at f
  refine ⟨k,?_⟩
  intro i l
  rw [f i l,Op.turn]
  change run x 13 (-20+↑(13:Nat)+↑i)=run x 13 (0+↑i+↑(13:Nat)-↑(20:Nat))
  congr 1 <;> omega

theorem pins (h : Contact x y a b) : x 0=a ∧ x 3=(!b) := by
  have u := large a b
  have r : (exposed a b).testBit 0=a ∧ (exposed a b).testBit 3=(!b) := by
    exact (by decide +kernel : ∀p q:Bool,(exposed p q).testBit 0=p ∧
      (exposed p q).testBit 3=(!q)) a b
  exact ⟨(h.held 0 (by omega)).symm.trans r.1,(h.held 3 (by omega)).symm.trans r.2⟩

end Rule30.Penta.Dial.Seesaw
