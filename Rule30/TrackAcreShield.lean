import Rule30.TrackAcreSurface

/-! Extend the common panel to the three cells west of the
trajectory and far enough east to determine forty-five ticks.
Its only variable is the current useful letter. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (Group useful focus)
open Rule30.Two.Feedback.Five
open Dwell (profile)
set_option Elab.async false

def cutoff (m : Nat) : Int := -57*↑m
def sheet (m : Nat) (a : Bool) := load (zero m) (slot a profile)

theorem extra (i : Nat) : start i=0 ∨ 939+711*(5*start i)≤57*(5*index i-4) := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 | 2 => right;decide
  | i+3 =>
    right
    rw [start,index,index,Nat.pow_succ]
    have u : 0<13^i := Nat.pow_pos (by decide)
    omega

theorem east_sheet (m : Nat) (a : Bool) (k : Int) (l : cutoff m≤k) (r : k<0) :
    sheet m a k=profile k := by
  have h := Dwell.fixed (zero m) (slot a profile) profile k
  rw [zero,List.length_replicate] at h
  exact (h (by unfold cutoff at l;omega) r).trans (Dwell.hold _ _ r)

private theorem compare (u : Word) (y : Row) (i : Nat) (k : Int)
    (l : u.length=5*start i) (r : k<220) :
    load u (load (zero (5*wait i)) y) (origin i+k)=
      load (zero (5*index i)) y (origin i+k) := by
  have p := pause i
  rcases extra i with e|m
  · have w : u=[] := List.length_eq_zero_iff.mp (by omega)
    rw [w,show wait i=index i by omega];rfl
  let g := 5*wait i-4
  have q : 5*wait i=g+4 := by unfold g;omega
  have a : u.length=(zero u.length).length := by simp [zero]
  have b : 939+711*u.length≤57*(u.length+g) := by unfold g;omega
  have v : origin i+k < -57*↑(u.length+g:Nat) := by unfold origin g;omega
  have t := Dwell.separate a b (load (zero 4) y) _ v
  rw [q,zeros,Dwell.append,
    show 5*index i=u.length+(g+4) by omega,zeros u.length,zeros g,
    Dwell.append,Dwell.append]
  exact t

theorem wide {x y : Row} {s : State} {u v : Word} {a : Bool} {i : Nat}
    (h : Live x (Fold.stream (u++zero (wait i)++a::v) ++ [true]) y s)
    (l : u.length=start i) (k : Int) (r : k<220) (e : -3≤k) :
    x (origin i+k)=sheet (5*index i) a (origin i+k) := by
  have m : Fold.stream (u++zero (wait i)++a::v) ++ [true]=Fold.stream u ++
      (zero (5*wait i) ++ a::false::false::false::false::(Fold.stream v ++ [true])) := by
    rw [←idle]
    simp [Fold.stream,Fold.block,List.flatMap_append]
  have p := h.base
  rw [m,Dwell.append,Dwell.append,load] at p
  have d := gap i
  rw [p _ (by unfold origin;omega),compare _ _ i k (by rw [Fold.width,l]) r]
  have z := Dwell.fixed (zero (5*index i)++[a])
    (load (false::false::false::false::(Fold.stream v++[true])) y) profile
  rw [Dwell.append,Dwell.append,List.length_append,List.length_singleton,zero,List.length_replicate] at z
  exact z (origin i+k) (by unfold origin;omega) (by unfold origin;omega)

theorem shelter (u v : List Group) (g : Group) (b : Bool)
    (k : Int) (l : -3≤k) (h : k<220) :
    let gs := u++g::v
    run (install gs b) 274 (site (count gs.length) u.length+k)=
      sheet (5*index u.length) (useful g) (origin u.length+k) := by
  let gs := u++g::v
  have r := TrackRibbon.initial (word gs b)
  rw [size] at r
  unfold TrackRibbon.pending at r
  rw [show word gs b=_ from split u v g b] at r
  have a : (early 0 (u.map useful)).length=start u.length := by
    have e := width (u.map useful) 0
    simpa [start] using e
  have f := wide r a k h l
  rw [←show word (u++g::v) b=_ from split u v g b] at f
  dsimp only
  rw [←f]
  dsimp only [focus,TrackRibbon.install,site,install,Fold.letter]
  unfold origin
  apply congrArg (run _ _)
  unfold gs
  omega

end Rule30.TrackAcre
