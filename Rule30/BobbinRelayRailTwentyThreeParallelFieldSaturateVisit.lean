import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same two bits are usable every twelve ticks until and
including the underflow. At the ninth tick of a visit the bits
are 00 at zero, 11 at one and 01 at every larger input.
Farther stock can already be changing during this experiment.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i j : Nat} {c : Bool}

def head (i : Nat) :=
  if i=0 then under else if i=1 then result else history.reverse

theorem Level.lead (h : Level x n i) : Future x n (head i) := by
  match i with
  | 0 | 1 => exact h.mark.future
  | i+2 =>
    have g : Distance x n (i+1) := h.pulses
    rw [Nat.add_comm] at g
    exact g.split.1.future

theorem Level.pair (h : Level x n i) (v : Open (drop x n)) :
    steps x 9 n=(i==1) ∧ steps x 9 (n+1)=(!(i==0)) := by
  let u := ((head i).take 9).reverse
  have a : u.length=9 := by
    unfold u
    match i with
    | 0 | 1 | _+2 => rfl
  have f := Live.split (x:=x) (n:=n) (u:=u) (a:=(head i).drop 9)
    (by unfold u;rw [List.reverse_reverse,List.take_append_drop];exact h.lead)
  have p := f.1
  rw [At,a] at p
  have r : ∀j<2,drop x n j=(2:Nat).testBit j := by
    intro j hj
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl
    · exact v.1
    exact v.2
  change drop (steps x 9) n 0=_ ∧ drop (steps x 9) n 1=_
  rw [Repeat.before,p,fillLocalMany r u 0 (by decide),fillLocalMany r u 1 (by decide),
    Repeat.many_ok]
  unfold u
  match i with
  | 0 | 1 => decide +kernel
  | i+2 => simp only [head,Nat.succ_ne_zero,if_false,Nat.succ.injEq,
                      show (i+2==1)=false by simp,show (i+2==0)=false by simp];decide +kernel

theorem stays (v : Open s) : Open (fillTrace history s) :=
  ⟨(initial s).1.trans v.1,(initial s).2.trans v.2⟩

theorem Level.visit (h : Level x n i) (v : Open (drop x n)) (l : j≤i) :
    Level (steps x (12*j)) n (i-j) ∧
    Open (drop (steps x (12*j)) n) ∧
    drop (steps x (12*j)) n=fillTrace (stack j) (drop x n) := by
  induction j with
  | zero => exact ⟨h,v,rfl⟩
  | succ j ih =>
    obtain ⟨g,a,b⟩ := ih (by omega)
    rw [show i-j=(i-(j+1))+1 by omega] at g
    obtain ⟨p,q⟩ := g.next rfl a
    rw [Nat.mul_succ,steps_add]
    refine ⟨p,?_,?_⟩
    · rw [q]
      exact stays a
    rw [q,b,show stack (j+1)=history++stack j by rfl,fill_append]

theorem visits (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (v : Open s)
    (l : j≤i) :
    let y := steps x (204+12*j)
    Level y (n+292) (i-j) ∧
      drop y (n+292)=fillTrace (stack j) s ∧
      steps y 9 (n+292)=(i-j==1) ∧ steps y 9 (n+293)=(!(i-j==0)) := by
  obtain ⟨p,q⟩ := subtract hn h d v
  obtain ⟨g,w,z⟩ := p.visit (by rw [q];exact v) l
  rw [q] at z
  dsimp only
  rw [steps_add x 204 (12*j)]
  exact ⟨g,z,g.pair w⟩

theorem physical (hn : 2≤n) (h : Running x n i c) (d : drop x n=install s) (v : Open s)
    (l : j≤i) :
    let t := 213 + 12*j
    Rule30.run (row x) t (↑t-↑(n+292:Nat))=(i-j==1) ∧
    Rule30.run (row x) t (↑t-↑(n+293:Nat))=(!(i-j==0)) := by
  change Machine.sample _ _ _=_ ∧ Machine.sample _ _ _=_
  rw [Machine.ordinary,Machine.ordinary,show 213+12*j=204+12*j+9 by omega,steps_add]
  exact (visits hn h d v l).2.2

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
