import Rule30.DoubleTapePentContact

/-!
The first 19-bit command is formed only after the station has
returned. Five common turns absorb its high bit into packet 2
or 3, even if the original opening still carries the other value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
open Two.Feedback Control Routing Routing.Op
open Rule30.Packet (Has)
set_option Elab.async false

def code (b : Bool) := if b then 385315 else 123171
def codes (b : Bool) := [code b,295808,140453,140453,140453]
def pending (d : Bool) (y : Row) := load d (Dense.load (codes false) y)
def short : Op := ⟨13,18,123171,10⟩

theorem safe (b : Bool) : (codes b).all Dense.safe=true := by decide +revert +kernel

private theorem protect : short.Safe := by constructor <;> decide +kernel

private theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  have e := safe b
  rw [codes,List.all_cons,Bool.and_eq_true] at e
  exact Dense.shielded e.1

variable {x y z : Row} {q d b : Bool} {n : Nat}

theorem restored (e : ∀ j< -1, x j=Dense.load (codes false) y j) (a : x (-1)=b) :
    LeftEq x (Dense.load (codes b) y) := by
  apply Contact.restored (q:=code false) (r:=code b)
    (y:=Dense.load [295808,140453,140453,140453] y)
    protect (valid false) (valid b) (by cases b <;> decide) e
  rw [a]
  cases b <;> rfl

theorem pending.pins (d : Bool) (e : Pins x n y) :
    Pins (pending d x) (96+n) (pending d y) := by
  rw [show 96+n=1+(19*(codes false).length+n) by
    rw [show (codes false).length=5 by rfl];omega]
  exact load.pins d (Dense.pins (safe false) e)

private def plans (b : Bool) : Dense.Steps :=
  if b then [(5,"33133"),(7,"33133"),(6,"33331"),(9,"33313"),(8,"33133")]
  else [(4,"33331"),(6,"31333"),(9,"31333"),(8,"1331311"),(10,"33331")]

private def high (r : Bool) := if r then 3 else 1

private theorem checked (r b : Bool) :
    Five.check (packet b) (codes b) (plans b) 2 (high r)=true := by
  decide +revert +kernel

/-- Independently of every cell above the separator, including
the residual copy of the returned phase on site −1. -/
theorem receive (a : Down z (Dense.load (codes b) y)) (sep : z (-2)=true) :
    Five.Held (port z 5) y (packet b) := by
  have f : Has (shift z (-2)) 0 2 (high (z (-1))) := by
    intro j hi
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl
    · change (high (z (-1))).testBit 0=z (-2)
      rw [sep];cases z (-1) <;> rfl
    change (high (z (-1))).testBit 1=z (-1)
    cases z (-1) <;> rfl
  exact Five.run_all (s:=packet b) (ps:=plans b) (x:=shift z (-2))
    (y:=y) (qs:=codes b) (safe b) a f (checked (z (-1)) b)

theorem command (l : Down x (pending d y)) (m : Signal x q) :
    Down (run x 1) (Dense.load (codes (d ^^ q)) y) :=
  restored (preserved l) (written l m)

theorem consume (l : Down x (pending d y)) (m : Signal x q)
    (same : ∀ j≤ -2, j≠ -3 → z j=run x 1 j) (pin : z (-3)=b) :
    Down z (Dense.load (codes b) y) ∧ Five.Held (port z 5) y (packet b) := by
  have a : Down z (Dense.load (codes b) y) := by
    apply restored _ pin
    intro j lo
    exact (same _ (by omega) (by omega)).trans (preserved l j lo)
  exact ⟨a,receive (b:=b) a ((same _ (by decide) (by decide)).trans (above l m))⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
