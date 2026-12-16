import Rule30.CopperGuardAtlasSource

/-!
An independent finite-state evaluation of the same table.
State zero is a pending match. State one is sticky acceptance.
State two is a failed literal. Only individual input literals
are copied into the program.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

def mismatch : Map := fun i => if i=1 then 1 else 2
def test (a b : Bool) : Map := if a=b then id else mismatch
def commit (b : Bool) : Map := fun i => if i=1 ∨ i=0 ∧ b=true then 1 else 0
def trial : Word → Word → List Map
  | [],[] => []
  | a::x,b::y => test a b :: trial x y
  | _,_ => [mismatch]
def clause (f : Word → Bool) (x y : Word) := trial x y ++ [commit (f y)]

theorem length (x y : Word) (h : x.length=y.length) : (trial x y).length=x.length := by
  induction x generalizing y with
  | nil => rw [show y=[] from List.length_eq_zero_iff.mp h.symm];rfl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => rw [trial,List.length_cons,ih y (by simpa using h),List.length_cons]

theorem join (f g : List Map) (i : State) :
    compute (f++g) i=compute g (compute f i) := by
  induction f generalizing i with
  | nil => rfl
  | cons a f ih => rw [List.cons_append,compute,compute,ih]

theorem check (x y : Word) (i : State) :
    compute (trial x y) i=if x=y then i else mismatch i := by
  induction x generalizing y i with
  | nil => cases y <;> simp [trial,compute]
  | cons a x ih =>
    cases y with
    | nil => simp [trial,compute]
    | cons b y =>
      rw [trial,compute,ih]
      by_cases h : a=b
      · simp [test,h]
      have e : mismatch (mismatch i)=mismatch i := by
        unfold mismatch
        split <;> simp_all
      simp [test,h,e]

theorem one (f : Word → Bool) (x y : Word) (b : Bool) :
    compute (clause f x y) (if b then 1 else 0)=
      if b=true ∨ x=y ∧ f y=true then 1 else 0 := by
  rw [clause,GuardTrack.applyLast,check]
  by_cases a : x=y
  · rw [if_pos a];cases b <;> simp [commit,a]
  rw [if_neg a]
  cases b <;> simp [commit,mismatch,a]

end Rule30.Copper.GuardAtlas
