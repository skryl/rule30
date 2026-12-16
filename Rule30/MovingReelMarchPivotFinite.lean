import Rule30.MovingReelMarchPivotExterior

/-!
A finite list of instructions, including all its delays, can use
one fixed pair of exteriors. The terminal phase compensates for
the time and displacement of the whole list.
-/
namespace Rule30.MovingReel.March.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base)
open ForwardLoom.Braid (view)
open Echo (Has route)
open Cache (keep)
open Center.Reverse (word)

def phase (p : Plan) (n : Nat) : Int := 252+39*↑(elapsed p n)-shift p n

def ahead (p : Plan) (q : Int) : Nat → Row
  | 0 => fun j=>bit (q+j)
  | n+1 => install (p 0) (ahead (skip p 1) q n)

def finite (p : Plan) (n : Nat) (a b : Bool) : Row := fun j=>
  if j<0 then route [keep,keep] (ahead p (phase p n) n) j else Fifo.seed a b j

variable (p : Plan) (n : Nat) (a b : Bool) {k : Nat}

theorem finiteRun (l : k≤n) :
    Echo.West (frame (finite p n a b) p k)
      (ahead (skip p k) (phase p n) (n-k)) ∧
    Has (frame (finite p n a b) p k) (Duo.live (pair p a b k).1 (pair p a b k).2) := by
  induction k with
  | zero =>
    have w : Echo.West (finite p n a b) (route [keep,keep] (ahead p (phase p n) n)) :=
      fun j g=>by rw [finite,if_pos g]
    have e : word (finite p n a b) 0 24=Fifo.source a b := by
      rw [Center.words_equal (y:=Fifo.seed a b) (b:=0)
        (fun _ _=>by rw [finite,if_neg (by omega)])]
      exact Fifo.initial a b
    rw [show skip p 0=p by funext j;simp [skip]]
    exact Duo.start w e
  | succ k ih =>
    have v := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega,ahead] at v
    rw [stepFrame,pair,show skip p (k+1)=skip (skip p k) 1 by funext j;simp [skip,Nat.add_assoc]]
    exact round v.1 v.2

theorem finiteHeld (l : k<n) (i : Nat) (le : i≤(p k).delay) :
    Triple.triple (hold (frame (finite p n a b) p k) i)=
      sign (p k).bit (pair p a b k).1 (pair p a b k).2 := by
  have v := finiteRun p n a b (show k≤n by omega)
  rw [show n-k=n-(k+1)+1 by omega,ahead] at v
  exact sites (waiting (u:=p k) v.1 v.2 le)

theorem finiteHeader (l : k<n) :
    issue (frame (finite p n a b) p k) (p k) (-1)=
      (!(key (p k).bit (pair p a b k).1 (pair p a b k).2)) := by
  have v := finiteRun p n a b (show k≤n by omega)
  rw [show n-k=n-(k+1)+1 by omega,ahead] at v
  have g := stored (u:=p k) v.1 v.2
  exact trigger g.1 g.2

theorem boundary (j : Int) (l : j< -(shift p n:Int)-32*↑(elapsed p n)) :
    finite p n a b j=bit (252+j) := by
  have w := (finiteRun p n a b (Nat.le_refl n)).1
  rw [Nat.sub_self,ahead] at w
  have e : Base (run (finite p n a b) (elapsed p n)) (-(shift p n:Int)) (phase p n) := by
    intro i g
    have h := w (i- -(shift p n:Int)) (by omega)
    rw [frame,view,show -(shift p n:Int)+(i- -(shift p n:Int))=i by omega] at h
    exact h
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past e j l]
  congr 1;unfold phase;omega

theorem east (j : Int) (h : 24≤j) : finite p n a b j=false := by
  simp [finite,Fifo.seed,show ¬j<0 by omega,show ¬j<24 by omega,
    show j≠11 by omega,show j≠12 by omega]

end Rule30.MovingReel.March.Pivot
