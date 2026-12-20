import Rule30.GridRevisitVisitQuadPulseBeatPins

/-!
Finite input on blank exteriors. An initial delay of at most 24 ticks aligns any nonnegative count with the 96-tick visits. Every eighth visit exposes both choices at the second marker.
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

namespace Quad.Pulse.Beat.Divider
open Twin.Stage
open Field.Machine (Fixed.supply Fixed.start)
open Arithmetic (Agree)

def copies (i : Nat) := (8*i+2)/3
def skip (i : Nat) := 3*copies i-8*i
def cut (i : Nat) := 16+56*copies i
def prep (i : Nat) := Rec.concat (reserve (skip i) raw.testBit) 73 Odometer.blank
def load (i : Nat) := Fixed.supply (copies i) false (prep i)
def time (i j : Nat) := 12*skip i+96*j
def cell (i t r : Nat) := (↑t-↑(cut i+r:Nat):Int)

theorem bound (i : Nat) : skip i≤2 := by unfold skip copies;omega

theorem finite (i r : Nat) : load i (cut i+73+r)=false := by
  rw [Nat.add_assoc]
  change drop (Fixed.supply _ _ (prep i)) (16+56*copies i) (73+r)=_
  rw [(Fixed.start _ _ _).2,prep,Rec.concat,if_neg (by omega)]
  rfl

theorem loaded (i : Nat) : Ready (steps (load i) (12*skip i)) (cut i) i := by
  obtain ⟨h,g⟩ := Fixed.start (copies i) false (prep i)
  rw [show 3*copies i=skip i+8*i by unfold skip copies;omega] at h
  have p : trace (steps (load i) (12*skip i)) (cut i) (12*skip i)=stack (skip i) := h.pulses.split.1
  refine ⟨h.delay,?_⟩
  intro r l
  change drop (steps (load i) (12*skip i)) (cut i) r=_
  have q : Agree 73 (prep i) (reserve (skip i) raw.testBit) := fun _ l => if_pos l
  have w := fillLocalMany q (stack (skip i)) r l
  rw [reserve,Repeat.packed] at w
  rw [Repeat.before,p,load,cut,g]
  exact w

theorem small (i j : Nat) (l : j≤i) :
    Running (steps (load i) (time i j+9)) (cut i+14) 0 (j==i) ∧
    Pins (steps (load i) (time i j+13)) (cut i) (j==i) ((j%8).testBit 0)
      ((j%8).testBit 1) ((j%8).testBit 2) := by
  rw [time,Nat.add_assoc (12*skip i) (96*j) 9,
    Nat.add_assoc (12*skip i) (96*j) 13,steps_add (load i) (12*skip i) (96*j+9),
    steps_add (load i) (12*skip i) (96*j+13)]
  exact ⟨(loaded i).first.read (by unfold cut;omega) l,(loaded i).pins l⟩

theorem large (i k : Nat) (l : 8*k≤i) :
    let y := steps (load i) (time i (8*k))
    let n := cut i
    let u := drop y (n+73)
    Output (steps y 47) n u (!(8*k==i)) ∧
    (∀z,Output (steps (set y n 13 12 z) 34) n u (!z)) ∧
    (∀z,Output (steps (set y n 13 14 z) 34) n u ((!(8*k==i)) ^^ z)) := by
  dsimp only
  have q := (loaded i).period l
  have hn : 2≤cut i := by unfold cut;omega
  rw [time,show 96*(8*k)=768*k by omega,steps_add (load i),
    show (8*k==i)=(8*(i-8*k)==0) by apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,beq_iff_eq];omega]
  exact ⟨launch hn q.1 q.2,flag hn q.1 q.2,low hn q.1 q.2⟩

theorem ordinary (i j : Nat) (l : j≤i) :
    let x := row (load i)
    let t := time i j+13
    let q := j%8
    Rule30.run x t (cell i t 12)=(j==i) ∧
    Rule30.run x t (cell i t 14)=q.testBit 0 ∧
    Rule30.run x t (cell i t 16)=q.testBit 1 ∧
    Rule30.run x (t+2) (cell i (t+2) 15)=q.testBit 0 ∧
    Rule30.run x (t+2) (cell i (t+2) 16)=(q.testBit 1 ^^ ((j==i) && q.testBit 0)) ∧
    Rule30.run x (t+2) (cell i (t+2) 60)=q.testBit 2 := by
  have e (t r : Nat) : Rule30.run (row (load i)) t (cell i t r)=steps (load i) t (cut i+r) := by
    rw [←run_eq,atTime,Cascade.frame,Int.zero_add];rfl
  dsimp only
  simp only [e,steps_add (load i) (time i j+13) 2]
  have a := (small i j l).2
  exact ⟨a.zero,a.low,a.middle,a.project⟩

theorem causal (i j : Nat) (l : j≤i) (z : Bool) :
    let x := row (load i)
    let t := time i j+13
    let q := j%8
    let y := Rec.trial x t (cell i t 12) z
    let w := Rec.trial x t (cell i t 14) z
    Rule30.run y 2 (cell i (t+2) 16)=(q.testBit 1 ^^ (z && q.testBit 0)) ∧
    Rule30.run w 2 (cell i (t+2) 16)=(q.testBit 1 ^^ ((j==i) && z)) := by
  let u := time i j+13
  have r := Rec.placed (load i) (cut i+12) u z (u+2) (cut i+16) (by omega)
  have s := Rec.placed (load i) (cut i+14) u z (u+2) (cut i+16) (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq,run_eq] at r s
  have a := (small i j l).2
  exact ⟨r.symm.trans (a.flag z).project.2.1,s.symm.trans (a.data z).project.2.1⟩

end Quad.Pulse.Beat.Divider

end Rule30.Grid.Revisit.Visit
