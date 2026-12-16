import Rule30.CompassQueueFlareReelSource

/-! Each pair has its own physical slot. A fixed, width-dependent eastern sender would ring unless a slot is active. The same sites translated to the right at speed one are available for the later controlled experiment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def gap (n : Nat) := 2*n+1
def width (n : Nat) := gap n*n
def edge (n : Nat) : Int := 26+286*↑(width n)
def ground (n : Nat) := yes (width n)
def due (n : Nat) := date (width n)
def slot (n i : Nat) : Int := 128+286*↑(gap n*i)
def spot (n i t : Nat) : Int := slot n i+↑t
def loadTime (r : Nat) := 143*r
def range (n : Nat) := 286*n
def clockAt (p : Nat) (b : Bool) := 143*p+if b then 22 else 11

def selected (v : Word) (t : Nat) (x : Int) :=
  (List.finRange v.length).any fun i => v[i.val] && decide (x=spot v.length i.val t)

theorem selection (v : Word) (t : Nat) (x : Int) : selected v t x=true ↔
    ∃i : Fin v.length,v[i.val]=true ∧ x=spot v.length i.val t := by
  simp [selected,List.finRange,List.mem_ofFn]

def inject (v : Word) (t : Nat) (x : Row) : Row := fun j =>
  if selected v t j then !(x j) else x j
def begin (v : Word) (r : Nat) :=
  inject v (loadTime r) (run (ground v.length) (loadTime r))
def path (v : Word) (r t : Nat) :=
  if t<loadTime r then run (ground v.length) t else run (begin v r) (t-loadTime r)
def signal (v : Word) (r t : Nat) := path v r t 2

variable {v : Word} {n i j t r : Nat} {x : Int}

theorem spacing (l : i<j) (n : Nat) :
    slot n i + 2*↑(range n) + 286 ≤ slot n j := by
  have g := Nat.mul_le_mul_left (gap n) l
  rw [Nat.mul_succ] at g
  unfold slot range gap at *
  omega

theorem margin (l : i<n) : slot n i + 2*↑(range n) + 184 ≤ edge n := by
  have g := spacing l n
  unfold slot edge width at *
  omega

theorem same_site (n i j t : Nat) : spot n i t=spot n j t ↔ i=j := by
  constructor
  · intro e
    rw [spot,spot] at e
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := spacing h n;omega
    · exact h
    have := spacing h n;omega
  exact fun h => by rw [h]

theorem here (l : i<v.length) (t : Nat) :
    selected v t (spot v.length i t)=v[i] := by
  apply Bool.eq_iff_iff.mpr
  rw [selection]
  constructor
  · rintro ⟨j,h,e⟩
    have q := (same_site ..).mp e
    subst i
    exact h
  intro h
  exact ⟨⟨i,l⟩,h,rfl⟩

theorem absent (h : true ∉ v) (t : Nat) (x : Row) : inject v t x=x := by
  funext j
  rw [inject,if_neg]
  rw [selection]
  rintro ⟨i,p,_⟩
  exact h (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,p⟩)

theorem after (_l : i<v.length) (a : spot v.length i t<x)
    (b : x≤spot v.length i t+2*↑(range v.length)) : selected v t x=false := by
  rw [←Bool.not_eq_true,selection]
  rintro ⟨j,_,e⟩
  rw [e,spot,spot] at a b
  rcases Nat.lt_trichotomy i j.val with p|p|p
  · have := spacing p v.length;omega
  · rw [p] at a;omega
  have := spacing p v.length;omega

theorem empty_path (h : true ∉ v) (r t : Nat) : path v r t=run (ground v.length) t := by
  rw [path]
  split
  · rfl
  rw [begin,absent h,←run_add,Nat.add_sub_of_le (by omega)]

theorem start (n : Nat) : ground n=Copy.flip bare (edge n) := by
  have v := (Mill.Socket.independent bare (width n) false false false).1
  rw [(Mill.Socket.ready _).opened.unchanged] at v
  rw [show edge n=Mill.Socket.lhs (width n) false by
    unfold edge Mill.Socket.lhs Mill.Socket.off Mill.base;simp;omega]
  exact v

theorem clear (h : x+↑t<edge n) : run (ground n) t x=run bare t x := by
  induction t generalizing x with
  | zero =>
    rw [run,run,start,Copy.flip,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (by omega),ih (by omega),ih (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
