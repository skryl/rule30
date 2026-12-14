import Rule30.CompassJourney

/-!
A scanner can feed its live answer into any journey, get the computed
answer at the original site, then resume reading the evolving word.
The whole system is again initialized for a scanner after each pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Trip
open Motion (Tape)
open Wake.Write (Command)
open Ruler

def scan (o : Command) (p : Journey) (w : Tape) := o.tile (supply p (contact false w))
def span (p : Journey) := 2634+elapsed p

variable {x : Row} {w : Tape} {o : Command} {p : Journey}

def Scanning (o : Command) (p : Journey) (w : Tape) (x : Row) :=
  Ready 1 (scan o p w) x

theorem Scanning.beginAt (h : Scanning o p w x) :
    Station (supply p (contact false w)) (shift (run x 953) 147) ∧
    run x 953 296=o.result (Wake.signal x) := by
  have a : Wake.Write.Active o (supply p (contact false w)) x := h
  refine ⟨fun i => ?_,a.table.2.2.2⟩
  rw [shift,show (148:Int)-i+147=295-i by omega]
  exact a.left i

private theorem shift_run (x : Row) (j : Int) (n : Nat) :
    run (shift x j) n=shift (run x n) j := by
  funext i
  rw [Wake.displaced,shift]

theorem Scanning.read (h : Scanning o p w x) :
    Station (contact false w) (shift (run x (953+elapsed p)) 147) ∧
    run x (953+elapsed p) 296=result p (o.result (Wake.signal x)) := by
  have e := execute p h.beginAt.1
  rw [shift_run,←run_add,shift,shift,show (149:Int)+147=296 by decide,h.beginAt.2] at e
  exact e

theorem Scanning.reset (h : Scanning o p w x) : Ready 1 w (run x (span p)) := by
  have a := h.read.1.enter
  rw [shift_run,←run_add] at a
  have e := Wake.launch a
  rwa [←run_add,show 953+elapsed p+838+843=span p by unfold span;omega] at e

def stepCode (o : Command) (p : Journey) :=
  (FiniteDriver.Machine.delay o.header 657).comp
    ((Driver.rewind o.low o.high 953).comp
      (Driver.armCode.comp ((compile p).comp (Driver.nandCode false))))

theorem step_ok (o : Command) (p : Journey) (w : Tape) :
    (stepCode o p).run w=scan o p w := by
  let z := supply p (contact false w)
  have r := Driver.realize (o.lead z) (arm z) 953 (fun i => by rw [Command.lead])
  rw [show o.lead z 1=o.low by rw [Command.lead],
      show o.lead z 0=o.high by rw [Command.lead]] at r
  rw [stepCode,FiniteDriver.Machine.combine,FiniteDriver.Machine.combine,
    FiniteDriver.Machine.combine,FiniteDriver.Machine.combine,Driver.arm_ok,
    compile_ok,Driver.nand_ok]
  change _ = o.tile z
  rw [show supply p (contact false w)=z by rfl,r]
  funext i
  rw [FiniteDriver.Machine.delay_ok,Command.tile]

def controller (o : Command) (p : Journey) := (stepCode o p).source

theorem controller_ok (o : Command) (p : Journey) :
    controller o p=scan o p (controller o p) := by
  rw [←step_ok]
  symm
  exact FiniteDriver.Machine.fixed _ ((FiniteDriver.Machine.delay_pos _ (by decide : 0<657)).comp _)

theorem controller_periodic (o : Command) (p : Journey) :
    ∃ a r : Nat, 0<r ∧ ∀ i≥a, controller o p (i+r)=controller o p i := by
  obtain ⟨a,r,h,_,e⟩ := (stepCode o p).periodic
  exact ⟨a,r,h,e⟩

theorem runs (h : Ready 1 (controller o p) x) (i : Nat) :
    Scanning o p (controller o p) (run x (span p*i)) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero]
    exact (show Ready 1 (scan o p (controller o p)) x by rwa [←controller_ok])
  | succ i ih =>
    rw [Nat.mul_succ,run_add]
    unfold Scanning
    rw [←controller_ok]
    exact ih.reset

theorem signals (h : Ready 1 (controller o p) x) (i : Nat) :
    let t := span p*i
    let b := o.result (Wake.signal (run x t))
    run x (t+953) 296=b ∧ run x (t+(953+elapsed p)) 296=result p b := by
  dsimp only
  rw [run_add,run_add x (span p*i) (953+elapsed p)]
  exact ⟨(runs h i).beginAt.2,(runs h i).read.2⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Trip
