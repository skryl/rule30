import Rule30.LampStopBorrowToggleWriteDigit
import Rule30.LampStopBorrowToggleWritePin

/-!
An expanded digit packet gives each input a separate literal command.
Its sum or difference is the new register. A third command either
inverts that generated bit or loads a constant. A fourth one supplies
the arithmetic direction. In the propagation case a single live
site carries the answer into the next operation.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Arithmetic.Pair
open Finite (install)
set_option Elab.async false
set_option maxHeartbeats 1500000

def bit (b : Bool) : Op := .change ⟨false,b⟩
def passes (sub a b : Bool) := a ^^ b ^^ sub
def choose (sub a b : Bool) : Op :=
  if passes sub a b then .change flip else .change ⟨true,a⟩
def packet (sub a b : Bool) := [bit a,bit b,choose sub a b,bit sub]

variable {x : Row} {v : List Op} {s sub a b : Bool}

theorem bit_apply (a s : Bool) : (bit a).apply s=(s ^^ a) := by cases s <;> cases a <;> rfl

theorem literal (h : Fits x (install (bit a :: v) s)) :
    run x 144 (-25)=a := by
  have z := (controls (Finite.fits x (bit a :: v) s) 1).2
  rw [Finite.agree h (by simp;omega)]
  exact z

theorem remainder (h : Fits x (install (packet sub a b ++ v) s)) :
    Fits (run x 576) (install (choose sub a b :: bit sub :: v) (a ^^ b ^^ s)) := by
  have z := Finite.one (Finite.one (o:=bit a) (v:=bit b :: choose sub a b :: bit sub :: v) h)
  rw [←run_add,bit_apply,bit_apply,
    show (s ^^ a ^^ b)=(a ^^ b ^^ s) by cases s <;> cases a <;> cases b <;> rfl] at z
  exact z

theorem raw (h : Fits x (install (packet sub a b ++ v) s)) :
    run x 144 (-25)=a ∧ run x 432 (-25)=b ∧ run x 576 (-19)=(a ^^ b ^^ s) ∧
      run x 1008 (-25)=sub := by
  have u := Finite.one (o:=bit a) (v:=bit b :: choose sub a b :: bit sub :: v) h
  have y := remainder h
  refine ⟨literal (v:=bit b :: choose sub a b :: bit sub :: v) h,?_,?_,?_⟩
  · rw [show (432:Nat)=288+144 from rfl,run_add];exact literal u
  · have u := Finite.raw y 0 (by omega)
    rw [Nat.mul_zero,run] at u;exact u
  · rw [show (1008:Nat)=576+288+144 from rfl,run_add,run_add]
    exact literal (Finite.one y)

theorem next (h : Fits x (install (packet sub a b ++ v) s)) :
    Fits (run x 1152) (install v ((op sub (a,b)).apply s)) := by
  have u := Finite.one (Finite.one (remainder h))
  rw [←run_add,←run_add,
    show (bit sub).apply ((choose sub a b).apply (a ^^ b ^^ s))=(op sub (a,b)).apply s by
      cases sub <;> cases a <;> cases b <;> cases s <;> rfl] at u
  exact u

theorem quiet (h : Fits x (install (packet sub a b ++ v) s)) {t : Nat} (l : t<1152) :
    ¬Probe.detector.fires (run x t) := by
  intro z
  obtain ⟨i,bound,r,e,_⟩ := (Finite.exact_time h t).mp z
  have p : choose sub a b ≠ .read := by unfold choose;split <;> intro f <;> contradiction
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · exact (by decide : ∀b,bit b ≠ .read) a e
  · exact (by decide : ∀b,bit b ≠ .read) b e
  · exact p e
  exact (by decide : ∀b,bit b ≠ .read) sub e

theorem driving (h : Fits x (install (packet sub a b ++ v) s)) (p : passes sub a b=true) :
    run x 718 (-10)=run x 576 (-19) := by
  have y := remainder h
  rw [choose,if_pos p] at y
  rw [show (718:Nat)=576+142 from rfl,run_add,(raw h).2.2.1]
  exact Finite.live y

def replace (x : Row) (d : Bool) := HiddenTile.Relay.put (run x 718) (-10) d

theorem steer (h : Fits x (install (packet sub a b ++ v) s)) (p : passes sub a b=true) (d : Bool) :
    Fits (run (replace x d) 434) (install v ((!d) ^^ sub)) := by
  have y := remainder h
  rw [choose,if_pos p] at y
  have z := Finite.one (Finite.steer y d)
  rw [←run_add,Finite.change,←run_add,bit_apply] at z
  exact z

theorem muted (h : Fits x (install (packet sub a b ++ v) s)) (p : passes sub a b=true)
    (d : Bool) {t : Nat} (l : t<434) : ¬Probe.detector.fires (run (replace x d) t) := by
  have y := remainder h
  rw [choose,if_pos p] at y
  have z := Finite.edited y d t
  rw [Finite.change,←run_add] at z
  intro alarm
  obtain ⟨n,_,q,r,_⟩ := z.mp alarm
  rcases show n=0 by omega with rfl
  exact (by decide : ∀b,bit b ≠ .read) sub r

end Rule30.LampStop.Borrow.Toggle.Write.Arithmetic.Pair
