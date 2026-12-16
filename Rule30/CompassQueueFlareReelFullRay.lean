import Rule30.CompassQueueFlareReelFullSignal

/-! All input symbols are available simultaneously as raw data on a single row at each of the first four contacts per input bit. Every one of these contacts is on a low clock phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t : Nat} {x : Int}

theorem clear_east (h : i<v.length) (a : port v.length i<x)
    (u : x≤port v.length i+2*↑(range v.length)) : layout v x=bare x := by
  have g := side h
  rw [layout,if_neg (by omega),reservoir,if_neg]
  rw [selection]
  rintro ⟨j,_,rfl⟩
  have p := amount (label i)
  have q := amount (label j.val)
  unfold port at a u
  rcases Nat.lt_trichotomy (lane v.length i) (lane v.length j.val) with l|l|l
  · have := spacing l v.length;omega
  · have e := (same_lane h j.isLt).mp l;subst i;omega
  have := spacing l v.length;omega

theorem cone (h : i<v.length) (a : port v.length i+↑j<x)
    (u : x+↑j≤port v.length i+2*↑(range v.length)) :
    run (layout v) j x=run bare j x := by
  induction j generalizing x with
  | zero => rw [run,run,clear_east h (by omega) (by omega)]
  | succ j ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (by omega) (by omega),
      ih (by omega) (by omega),ih (by omega) (by omega)]

def fast (j : Nat) :=
  if j=0 then 0 else 143*((j-1)/2)+if j%2=1 then 126 else 132
def tick (n j : Nat) :=
  if j≤4*n then fast j else due n+11*j+j%2
def taps (f : Nat → Row) (n j : Nat) :=
  List.ofFn fun i : Fin n => f (tick n j) (port n i.val+↑(tick n j))

theorem fast_bound (l : j≤4*n) : fast j≤range n := by
  unfold fast range;split <;> try split <;> omega
  all_goals omega

theorem before (n : Nat) : range n<report n ∧ report n<due n := by
  have g := Nat.mul_le_mul_right n (by unfold gap;omega : 1≤gap n)
  unfold range report due date width;omega

theorem fast_order (j : Nat) : fast j<fast (j+1) := by
  unfold fast;split <;> simp only [Nat.succ_ne_zero,if_false] <;> split <;> try split <;> omega
  all_goals omega

theorem ordered (n j : Nat) : tick n j<tick n (j+1) := by
  rw [tick,tick]
  split
  · rename_i e
    have u := fast_bound e
    have a := before n
    split
    · exact fast_order j
    omega
  rw [if_neg (by omega)]
  omega

theorem phase0 (j : Nat) : fast j%11=0 ∨ fast j%11=5 := by
  unfold fast
  split
  · decide
  split <;> omega

theorem low_beat (l : j≤4*v.length) : run (layout v) (tick v.length j) 2=false := by
  have c : trace (layout v) 2 (fast j)=clock (fast j) := by
    by_cases a : running v
    · exact quiet a _
    have z := before v.length
    have g := fast_bound l
    exact (sounded a).1 _ (by omega)
  rw [trace,clock] at c
  rw [tick,if_pos l,c]
  rcases phase0 j with e|e
  · rw [same (j:=40) (by omega)];decide
  rw [same (j:=40+39*5) (by omega)];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
