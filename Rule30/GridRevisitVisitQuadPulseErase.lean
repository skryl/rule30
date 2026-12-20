import Rule30.GridRevisitVisitQuadPulseProbe

/-!
The second computation receives the first answer only in the number of pulses. A fixed hold clears the carried data bit while preserving the count. A live gate in the new register reads the delay into independent operands and can repeat the test while pulses remain.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Charge
open Power (epoch)

def tail (p q : Bool) := beforeStep false false .hold (mount (source p q))
def out (i u : Nat) := landing i u+800
def base (i u : Nat) := gap i u+540
def run (i u : Nat) (b c h p q : Bool) := lay i u b c h (tail p q)
def delay (u : Nat) (z : Bool) := if z then 0 else u

variable {x s : Tape} {n m u r : Nat} {h b c p q z : Bool}

theorem erase (hn : 2≤n) (a : Running x n u z)
    (l : drop x n=beforeStep false false .hold s) :
    Running (steps x 540) (n+800) u false ∧ drop (steps x 540) (n+800)=s := by
  have f := afterStep (a:=false) (b:=false) (op:=.hold) (s:=s) hn a l (by simp [Legal])
  rw [show TwentyThree.ArrayBit.Parallel.carry z false false=false by cases z <;> rfl] at f
  exact f

def Clean (x : Tape) (n m : Nat) (p q : Bool) :=
  Running x n (count (2+m)) false ∧ input x n (source p q)

theorem clean (i u : Nat) (b c h p q : Bool) :
    Clean (steps (run i u b c h p q) (base i u)) (out i u) (delay u (writeC h b c)) p q := by
  obtain ⟨g,e⟩ := begin i u b c h (tail p q)
  obtain ⟨w,a⟩ := erase (s:=mount (source p q)) (by unfold landing Power.start;omega) g e
  rw [Clean,run,base,out,steps_add]
  exact ⟨w,fun j _ => congrFun a j⟩

theorem changed (i u : Nat) (b c h p q z : Bool) :
    Clean (steps (copy i u b c h z (tail p q)) (98+spend u+540)) (out i u) (delay u z) p q := by
  obtain ⟨g,e⟩ := reroute i u b c h z (tail p q)
  obtain ⟨w,a⟩ := erase (s:=mount (source p q)) (by unfold landing Power.start;omega) g e
  rw [Clean,out,steps_add]
  exact ⟨w,fun j _ => congrFun a j⟩

theorem Clean.first (a : Clean x n u p q) :
    Contact (steps x (contactDate 2)) n (decide (0<u)) p q true false ∧
    (0<u → Running (steps x (date 2+52)) n (8192*u-3) false) := by
  have g := (advances (initial p q)).2
  exact ⟨Probe.check a.1 (initial p q).pair.clock.east a.2 g,Probe.remaining a.1⟩

theorem Clean.all (a : Clean x n (32*u) p q) (j : Nat) (l : j≤u) :
    let m := 2+32*j
    Contact (steps x (contactDate m)) n (decide (j<u)) p q true false ∧
    (j<u → Running (steps x (date m+52)) n (8192*(32*(u-j))-3) false) :=
  Probe.visit a.1 a.2 j l

def answer (z p q : Bool) := q ^^ ((!z) && p)

theorem Clean.read (a : Clean x n (delay u z) p q) (l : 0<u) :
    steps x (date 2+45) (n+37)=z ∧
    steps x (date 2+46) (n+39)=answer z p q ∧
    (z=false → Running (steps x (date 2+52)) n (8192*u-3) false) := by
  obtain ⟨g,e⟩ := a.first
  rw [show decide (0<delay u z)=(!z) by cases z <;> simp [delay,l]] at g
  refine ⟨g.key.trans (by simp),g.toffoli,?_⟩
  intro z0
  rw [z0,delay,if_neg (by decide)] at e
  exact e l

theorem result (i u : Nat) (b c h p q : Bool) (l : 0<u) :
    let x := run i u b c h p q
    let n := out i u
    let y := writeC h b c
    steps x (base i u+(date 2+45)) (n+37)=y ∧
    steps x (base i u+(date 2+46)) (n+39)=answer y p q ∧
    (y=false → Running (steps x (base i u+(date 2+52))) n (8192*u-3) false) := by
  have z := (clean i u b c h p q).read l
  dsimp only
  rw [steps_add,steps_add _ (base i u) (date 2+46),steps_add _ (base i u) (date 2+52)]
  exact z

theorem rerouted (i u : Nat) (b c h p q z : Bool) (l : 0<u) :
    let x := copy i u b c h z (tail p q)
    let n := out i u
    let t := 98+spend u+540
    steps x (t+(date 2+45)) (n+37)=z ∧
    steps x (t+(date 2+46)) (n+39)=answer z p q ∧
    (z=false → Running (steps x (t+(date 2+52))) n (8192*u-3) false) := by
  have w := (changed i u b c h p q z).read l
  dsimp only
  rw [steps_add,steps_add _ (98+spend u+540) (date 2+46),
    steps_add _ (98+spend u+540) (date 2+52)]
  exact w

end Quad.Pulse.Charge

end Rule30.Grid.Revisit.Visit
