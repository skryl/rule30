import Rule30.HiddenTileBefore

/-!
Prepare the lower rays once, before the run. The inverse of the XOR at
one lower ray only uses the effective pair immediately above it. Until
the readout that pair agrees with the idle interface on both inputs.
-/
namespace Rule30.HiddenTile.Station
open Ruler (frame)

def target (i : Nat) := decide (i<7 ∨ i%2=0)
def prepend (u : Bool × Bool) (bit : Bool) := (bit ^^ (u.1 || u.2),u.1)

def ladder (t : Nat) (y : Nat → Bool) : Nat → Bool × Bool
  | 0 => (lane false t (-2), lane false t (-1))
  | i+1 => prepend (ladder t y i) (y i)

/-- Rays are numbered leftwards, starting immediately below the port. -/
def rewind (t : Nat) : Nat → Nat → Bool
  | 0 => target
  | u+1 => fun i => (ladder t (rewind (t+1) u) (i+1)).1

def Calibrated (x : Row) (n : Nat) :=
  ∀ i : Nat, x (port n-↑i-1)=rewind 0 (moment n) i

def Protected (x : Row) (n : Nat) :=
  ∀ t<moment n, Gate.Cold (frame x t) (port n) t

theorem Upper.protected {x : Row} {n : Nat} {b : Bool} (h : Upper x n b) : Protected x n :=
  fun _ ht => h.cold ht

theorem recover {x : Row} {j : Int} {t : Nat} {y : Nat → Bool}
    (c : Gate.Cold (frame x t) j t)
    (h : ∀ i : Nat, frame x t (j-↑i-1)=(ladder t y (i+1)).1) (i : Nat) :
    frame x (t+1) (j-↑i-1)=y i := by
  have g : (frame x t (j-↑i) || frame x t (j-↑i+1))=
      ((ladder t y i).1 || (ladder t y i).2) := by
    cases i with
    | zero => simpa only [Int.natCast_zero,Int.sub_zero] using c.2
    | succ i =>
      rw [show j-↑(i+1)+1=j-↑i by omega, show j-↑(i+1)=j-↑i-1 by omega,h]
      have z : frame x t (j-↑i)=(ladder t y i).1 := by
        cases i with
        | zero => simpa only [Int.natCast_zero,Int.sub_zero] using c.1
        | succ i => rw [show j-↑(i+1)=j-↑i-1 by omega,h]
      rw [z]
      rfl
  rw [advance,show j-↑i-1+1=j-↑i by omega, show j-↑i-1+2=j-↑i+1 by omega,h,localRule,g]
  simp [ladder,prepend]

theorem Calibrated.trace {x : Row} {n : Nat}
    (cal : Calibrated x n) (h : Protected x n) (t u : Nat) (e : t+u=moment n) :
    ∀ i : Nat, frame x t (port n-↑i-1)=rewind t u i := by
  induction t generalizing u with
  | zero =>
    rw [Ruler.origin,show u=moment n by omega]
    exact cal
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact recover (h t (by omega)) (y:=rewind (t+1) u) z

theorem Calibrated.arrives {x : Row} {n : Nat}
    (cal : Calibrated x n) (h : Protected x n) (i : Nat) :
    run x (moment n) (-↑i-1)=target i := by
  have g := cal.trace h (moment n) 0 rfl i
  rw [frame,port,show -↑(moment n)-↑i-1+↑(moment n)= -↑i-1 by omega] at g
  exact g

end Rule30.HiddenTile.Station
