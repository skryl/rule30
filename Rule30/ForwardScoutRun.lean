import Rule30.ForwardScoutWrite

/-!
The same scouts suffice at every actual step, including steps on
bits written by the program itself. These are read-only probes.
-/
namespace Rule30.ForwardScout
open Rotor.Front.Pair.Compass
open Queue.Echo (Test)
open CTS (Program Config)
open Pulse (Word)
open ForwardSlice (Device device)
open ForwardTandem (item Film)
open ForwardLocal (System Active)
open ForwardBounce (Desk State Seen Read)

def Command (L : Film) (d : Nat) (a : Desk) (table : Device) (x y : State) :=
  ∃ bit b, Read (probe L d) x.front (some bit) b ∧
    Emit L d a (item table x.slot bit) b y.front ∧ y.slot=(x.slot+1)%table.size

inductive Reports (L : Film) (d : Nat) (a : Desk) (table : Device) (test : Test) : State → Prop
  | read {x} : Seen (probe L d) test x → Reports L d a table test x
  | follow {x y} : Command L d a table x y →
      Reports L d a table test y → Reports L d a table test x

variable {R : Desk → Prop} {d : Nat} {L : Film} {a : Desk} {w : Word}
  {p : Program} {table : Device} {x y : State} {c : Config p} {test : Test}

theorem Fits.seen (f : Fits L d R) (h : R x.front) :
    Seen (probe L d) test x ↔ Seen (ForwardLocal.probe d) test x := by
  simp only [Seen,f.read h]

theorem Fits.command (f : Fits L d R) (h : R a) (k : R x.front) :
    Command L d a table x y ↔ ForwardLocal.Command d a table x y := by
  simp only [Command,ForwardLocal.Command,f.read k,f.emit h]

theorem Fits.reports (f : Fits L d R) (s : System d w a R) (h : Active w R x c) :
    Reports L d a (device p) test x ↔ ForwardLocal.Reports d a (device p) test x := by
  constructor
  · intro u
    induction u generalizing c with
    | read z => exact .read ((f.seen h.2.1).mp z)
    | follow z _ ih =>
      have v := (f.command s.ready h.2.1).mp z
      exact .follow v (ih (s.advance h v))
  intro u
  induction u generalizing c with
  | read z => exact .read ((f.seen h.2.1).mpr z)
  | follow z _ ih =>
    exact .follow ((f.command s.ready h.2.1).mpr z) (ih (s.advance h z))

end Rule30.ForwardScout
