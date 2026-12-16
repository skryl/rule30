import Rule30.CompassBellApertureSevenSoundPortRivetAbacusAlarm

/-! The closing displays at fixed sites. A continuing run has
seven commands per thirteen ticks. On a positive run, the
closing occupancy tap drops on the first local 0010. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data unequal)

def later (x : Row) : Nat → Word
  | 0 => if x 0 then [x (-3),x (-2),x (-1)] else []
  | 1 => [x 0,x (-1)]
  | 2 => [x 0]
  | 3 => [x 0]
  | 4 => [x 0,x (-2),x (-1)]
  | 5 => [x (-2),x 0]
  | _ => [x (-1)]

def read (x : Row) (m k : Nat) : Word :=
  let t:=time m k
  if k<release m then earlyView x m t k
  else if k<finish m then flight x m t (k-release m)
  else later x ((k-finish m)%7)

def view (y : Nat → Row) (m k : Nat) := read (y (time m k)) m k

variable {x : Row} {p q : Data} {w : Word} {m k r j : Nat}
    {f : Flips} {y : Nat → Row}

theorem loopAt (h : Lower x 0 (12+r)) (l : r<7) : later x r=loop r := by
  have a : x 0=ground (12+r) 0 := h 0
  have b : x (-1)=ground (12+r) 1 := h 1
  have c : x (-2)=ground (12+r) 2 := h 2
  have d : x (-3)=ground (12+r) 3 := h 3
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega with
    e|e|e|e|e|e|e <;> subst r <;> simp only [later,loop,a,b,c,d] <;> decide +kernel

theorem atEnd (y : Nat → Row) (m i : Nat) :
    view y m (finish m+i)=later (y (tailAt m i)) (i%7) := by
  rw [view,read]
  simp only [atTail,if_neg (show ¬finish m+i<release m by unfold finish;omega),
    if_neg (show ¬finish m+i<finish m by omega),Nat.add_sub_cancel_left]

theorem Install.final (h : Install x p w) (v : Good w.length)
    (e : unequal q=parity (unequal p) f (w.length+1))
    (a : finish w.length≤k) (g : Covers w.length k q) :
    view (movie x w.length f) w.length k=(current q w k).tape := by
  cases u : unequal q with
  | true =>
    have l : k≤finish w.length := g.resolve_right (by simp [u])
    have r := (h.trigger v (e.symm.trans u)).ring.missed
    rw [show 30+13*periods w.length=first w.length by unfold periods first reach;omega] at r
    rw [show k=finish w.length+0 by omega,atEnd]
    change later (movie x w.length f (first w.length)) 0=_
    rw [later,r]
    exact Eq.symm (terminal v u).1
  | false =>
    let i := k-finish w.length
    have l := h.guard v (t:=tailAt w.length i) (.inr (e.symm.trans u))
    have z := loopAt (r:=i%7) (l.phase (by unfold tailAt first reach;omega)) (by omega)
    have q := cycle v u (i/7) (r:=i%7) (by omega)
    rw [show turn w.length (i/7)+i%7=finish w.length+i by unfold turn;omega] at q
    rw [show k=finish w.length+i by unfold i;omega,atEnd,z,q]

theorem Install.flying (h : Install x p w) (v : Good w.length)
    (l : j≤w.length) (e : unequal q=parity (unequal p) f (j+1)) :
    view (movie x w.length f) w.length (release w.length+j)=
      (current q w (release w.length+j)).tape := by
  have a := h.stored v f l
  have b := (h.changes v f l).2
  simp only [view,Abacus.read,atRequest l,if_neg (show ¬release w.length+j<release w.length by omega),
    if_pos (show release w.length+j<finish w.length by unfold finish;omega),
    Nat.add_sub_cancel_left,flight,body q w (by have := v.1;omega) l,cfg,hold,payload,e,b,
    a.store (i:=j) (n:=w.length-j) (by omega)]

theorem Install.before (h : Install x p w) (v : Good w.length) (f : Flips)
    (l : k<release w.length) :
    view (movie x w.length f) w.length k=(current p w k).tape := by
  have a : time w.length k<request w.length 0 := by
    have u : time w.length k<time w.length (release w.length) := by
      generalize release w.length=n at l ⊢
      induction l with
      | refl => exact increasing v k
      | step _ ih => exact Nat.lt_trans ih (increasing v _)
    rw [←atRequest (m:=w.length) (j:=0) (by omega)];exact u
  simp only [view,Abacus.read,if_pos l,movie,if_pos a]
  exact h.early v l

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
