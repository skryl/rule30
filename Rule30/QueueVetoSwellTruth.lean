import Rule30.QueueVetoSwellEdit

/-! Every positive diagnostic produces 101001 exactly at the
first deviation from the same oscillator. Every negative reaches
the protected invariant by tick 216 and remains silent forever. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)

def report (a b i : Bool) : Nat :=
  if a ^^ i then (if a then (if b then 354 else 200) else if b then 354 else 332)
  else if a then (if b then 200 else 222) else if b then 420 else 244

variable (a b i j : Bool)

set_option maxHeartbeats 40000000 in
theorem verify (h : expected a b i j=true) :
    result (data a b) (plan a b i j) (report a b i) := by
  unfold result good
  cases a <;> cases b <;> cases i <;> cases j
  all_goals first | contradiction | decide +kernel

set_option maxHeartbeats 20000000 in
theorem enters (h : expected a b i j=false) :
    good (data a b) (plan a b i j) 216 ∧ mode 216 (packed a b i j 216)=true := by
  unfold good
  cases a <;> cases b <;> cases i <;> cases j
  all_goals first | contradiction | decide +kernel

theorem steady (h : expected a b i j=false) (t : Nat) (l : 216≤t) :
    mode t (packed a b i j t)=true := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases w : t+1=216
    · rw [w];exact (enters a b i j h).2
    have u := Rule30.TideKernel.Watch.advance (ih (by omega))
    have q : plan a b i j (t+1)=none := by
      unfold plan due
      repeat' first | split | rfl | omega
    unfold packed
    rw [word,q]
    exact u

theorem earlier (h : expected a b i j=true) (n : Nat) (l : n<report a b i) :
    column a b i j n=tone n :=
  (output a b i j n).trans ((verify a b i j h).2.2.1 ⟨n,l⟩)

theorem first (h : expected a b i j=true) : First (column a b i j) (report a b i) := by
  have g := verify a b i j h
  exact contact g.1 g.2.1 (earlier a b i j h) ((output a b i j _).trans g.2.2.2)

theorem quiet (h : expected a b i j=false) (t : Nat) : column a b i j t=tone t := by
  rw [output]
  by_cases l : t<216
  · exact (enters a b i j h).1 ⟨t,l⟩
  exact Rule30.TideKernel.Watch.read (steady a b i j h t (by omega))

theorem truth : heard (column a b i j) ↔ expected a b i j=true := by
  cases e : expected a b i j
  · exact iff_of_false (silence (quiet a b i j e)) (by decide)
  exact iff_of_true ⟨_,(first a b i j e).1⟩ rfl

end Rule30.QueueVeto.Swell
