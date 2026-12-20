import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfSixPaths

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Constructing arbitrary functions on six values. First merge equal-output classes. Then place their representatives using transpositions. Unused operations can exchange a value with itself.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half.Six

def points : List Point := [0,1,2,3,4,5]

theorem all (a : Point) : a ∈ points := by decide +revert

def choose (f : Table) (y : Point) : Point :=
  if f 0=y then 0 else if f 1=y then 1 else if f 2=y then 2 else
  if f 3=y then 3 else if f 4=y then 4 else 5

def repr (f : Table) (a : Point) := choose f (f a)

theorem image (f : Table) (a : Point) : f (repr f a)=f a := by
  unfold repr choose
  split
  · assumption
  split
  · assumption
  split
  · assumption
  split
  · assumption
  split
  · assumption
  have p := all a
  simp [points] at p
  rcases p with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction

theorem idempotent (f : Table) (a : Point) : repr f (repr f a)=repr f a := by
  change choose f (f (repr f a))=_
  rw [image f a]
  rfl

def collapse (f : Table) : List Point → Word
  | [] => []
  | a::r => mergeWord a (repr f a) ++ collapse f r

theorem countCollapse (f : Table) (r : List Point) : (collapse f r).length=12*r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [collapse,List.length_append,mergeWord,length,ih,List.length_cons]
    omega

theorem collapseAction (f : Table) (r : List Point) (a : Point) :
    act (collapse f r) a=if a ∈ r then repr f a else a := by
  induction r generalizing a with
  | nil => simp [collapse,act]
  | cons x r ih =>
    rw [collapse,compose,identify,merge]
    by_cases p : a=x
    · subst x
      rw [if_pos rfl,ih,idempotent]
      simp
    rw [if_neg p,ih]
    simp [p]

def SameFibers (f g : Table) := ∀x y,g x=g y ↔ f x=f y

theorem fibers (f : Table) : SameFibers f (repr f) := by
  intro x y
  constructor
  · intro e
    have z := congrArg f e
    rwa [image f x,image f y] at z
  intro e
  unfold repr
  rw [e]

theorem involution (x y a : Point) : swap x y (swap x y a)=a := by
  decide +revert +kernel

theorem SameFibers.after {f g : Table} (e : SameFibers f g) (a : Point) :
    SameFibers f (swap (g a) (f a) ∘ g) := by
  intro x y
  rw [←e x y]
  constructor
  · intro u
    have z := congrArg (swap (g a) (f a)) u
    simpa only [Function.comp_apply,involution] using z
  exact congrArg _

def place (f : Table) : List Point → Table → Word
  | [],_ => []
  | a::r,g => swapWord (g a) (f a) ++ place f r (swap (g a) (f a) ∘ g)

theorem countPlace (f : Table) (r : List Point) (g : Table) :
    (place f r g).length=9*r.length := by
  induction r generalizing g with
  | nil => rfl
  | cons a r ih =>
    rw [place,List.length_append,swapWord,length,ih,List.length_cons]
    omega

theorem placeAction (f g : Table) (r : List Point) (a : Point)
    (e : SameFibers f g) (q : a ∈ r ∨ g a=f a) :
    act (place f r g) (g a)=f a := by
  induction r generalizing g with
  | nil => exact q.resolve_left (by simp)
  | cons x r ih =>
    rw [place,compose,exchange]
    apply ih _ (e.after x)
    rw [List.mem_cons] at q
    rcases q with (rfl | p) | p
    · exact Or.inr (by simp [swap])
    · exact Or.inl p
    right
    simp only [Function.comp_apply,swap]
    by_cases h : g a=g x
    · exact (if_pos h).trans ((e a x).mp h).symm
    rw [if_neg h]
    exact (if_neg (by rw [p];exact mt (e a x).mpr h)).trans p

def compile (f : Table) := collapse f points ++ place f points (repr f)

theorem correct (f : Table) (a : Point) : act (compile f) a=f a := by
  rw [compile,compose,collapseAction,if_pos (all a)]
  exact placeAction _ _ _ _ (fibers f) (Or.inl (all a))

theorem size (f : Table) : (compile f).length=126 := by
  rw [compile,List.length_append,countCollapse,countPlace]
  rfl

theorem table (f : Table) (a : Point) (hn : 2≤n) (h : Running x n a.val false)
    (d : drop x n=script (compile f) s) :
    Running (steps x 509418) (n+774648) (f a).val false ∧
    drop (steps x 509418) (n+774648)=s := by
  have q := drive (compile f) a hn h d
  rw [correct,size] at q
  exact q

end Half.Six

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
