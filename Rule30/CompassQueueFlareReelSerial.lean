import Rule30.CompassQueueFlareReelResult

/-!
One external control opportunity for each generated pair on the same run. Consecutive
opportunities are 143 ticks apart. The eastern rays are independent over the finite active
window.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def dateAt (n i : Nat) := loadTime (n+i)
def whereAt (n i : Nat) := spot n i (dateAt n i)
def assign (v : Word) (i : Nat) (y : Row) :=
  if v[i]?.getD false then Copy.flip y (whereAt v.length i) else y

def timeline (v : Word) : Nat → Nat → Row
  | 0,t => run (ground v.length) t
  | i+1,t =>
    let a := dateAt v.length i
    if t<a then timeline v i t else run (assign v i (timeline v i a)) (t-a)

def trajectory (v : Word) := timeline v v.length
def beat (v : Word) (t : Nat) := trajectory v t 2
def inspect (v : Word) (j : Nat) := reader (trajectory v) v.length j

variable {v : Word} {n i j t k s : Nat} {x m : Int} {y z : Row}

theorem remains (l : dateAt v.length k≤s) (a : s≤t) :
    run (timeline v k s) (t-s)=timeline v k t := by
  cases k with
  | zero => rw [timeline,timeline,←run_add,Nat.add_sub_of_le a]
  | succ k =>
    have u : dateAt v.length k≤s := by unfold dateAt loadTime at *;omega
    simp only [timeline,if_neg (by omega : ¬s<dateAt v.length k),
      if_neg (by omega : ¬t<dateAt v.length k)]
    rw [←run_add,show s-dateAt v.length k+(t-s)=t-dateAt v.length k by omega]

theorem east_run (h : ∀r,x≤r → y r=z r) (u : x+↑t≤m) : run y t m=run z t m := by
  induction t generalizing m with
  | zero => rw [run,run];exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (by omega),ih (by omega),ih (by omega)]

theorem west_run (h : ∀r,r<x → y r=z r) (u : m+↑t<x) : run y t m=run z t m := by
  induction t generalizing m with
  | zero => rw [run,run];exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (by omega),ih (by omega),ih (by omega)]

theorem assigned (h : x≠whereAt v.length i) (y : Row) : assign v i y x=y x := by
  rw [assign]
  split
  · rw [Copy.flip,if_neg h]
  rfl

theorem eastern (v : Word) (k t : Nat) (a : spot v.length k t≤x) :
    timeline v k t x=run (ground v.length) t x := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    have g := spacing (by omega : k<k+1) v.length
    rw [timeline]
    split
    · exact ih t (by unfold spot at *;omega)
    conv => rhs;rw [←Nat.add_sub_of_le (show dateAt v.length k≤t by omega),run_add]
    apply east_run (x:=spot v.length (k+1) (dateAt v.length k)) _ (by unfold spot at *;omega)
    intro r l
    rw [assigned (by unfold whereAt;unfold spot at *;omega),
      ih _ (by unfold spot at *;omega)]

theorem western (l : i≤k) (a : x+↑t<slot v.length i) :
    timeline v k t x=timeline v i t x := by
  induction k with
  | zero => rw [show i=0 by omega]
  | succ k ih =>
    by_cases e : i=k+1
    · rw [e]
    have g : slot v.length i≤slot v.length k := by
      rcases Nat.eq_or_lt_of_le (by omega : i≤k) with w|w
      · simp [w]
      have := spacing w v.length;omega
    rw [timeline]
    split
    · exact ih (by omega)
    rw [←ih (by omega),←remains (Nat.le_refl (dateAt v.length k)) (by omega : dateAt v.length k≤t)]
    apply west_run (x:=whereAt v.length k) _ (by unfold whereAt spot;omega)
    exact fun r p => assigned (by omega) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
