import Rule30.CompassBellApertureFiveRest

/-!
A spatial cut in the INITIAL row between two consecutive computations.
A long enough stock of the twelve-cell word separates their supports
despite compiling the left rail backwards.
-/
namespace Rule30.Watched.Control.Motion.Quint.Space

open Twelve.Guard (band back blocks)
open Fifteen.Relay.Cycle (Same)

private def Agree (s u : Row) := ∀ i : Nat, s (-↑i)=u (-↑i)

private theorem recover (s : Row) (j : Int) :
    s (j-1)=localRule (step s j) (s j) (s (j+1)) := by
  rw [step]
  cases s (j-1) <;> cases s j <;> cases s (j+1) <;> rfl

private theorem backwards {s u : Row}
    (h : Agree (step s) (step u)) (a : s 0=u 0) (b : s 1=u 1) : Agree s u := by
  have z (k : Nat) : s (-↑k)=u (-↑k) ∧ s (-↑k+1)=u (-↑k+1) := by
    induction k with
    | zero => simpa using And.intro a b
    | succ k ih =>
      rw [show -↑(k+1:Nat)= -↑k-(1:Int) by omega,
        show -↑k-(1:Int)+1= -↑k by omega,recover s,recover u,h,ih.1,ih.2]
      trivial
  exact fun i => (z i).1

private theorem earlier {s u : Row} {n t : Nat} (le : n≤t)
    (hs : band (run s n) t) (hu : band (run u n) t)
    (h : Agree (run s n) (run u n)) : Agree s u := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    obtain ⟨t,rfl⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
    have a := back (s:=run s n) hs
    have b := back (s:=run u n) hu
    have e (i : Int) (lo : 0≤i) (hi : i≤1) : run s n i=run u n i := by
      rw [a i lo (by omega),b i lo (by omega)]
    exact ih (t:=t) (by omega) (fun i l r => a i (by omega) r)
      (fun i l r => b i (by omega) r)
      (backwards h (e 0 (by decide) (by decide)) (e 1 (by decide) (by decide)))

theorem separate {m n : Program} {x y d : Nat}
    (a : legal m x=true) (b : legal n y=true)
    (u : width m=width n) (v : time m=time n)
    (z : 8*time m+21≤12*d) (p : Rail)
    (j : Nat) (hj : width m+12*d≤j) :
    compile (m++strip d) p j=compile (n++strip d) p j := by
  let s := start (m++strip d) p x
  let r := start (n++strip d) p y
  let t := 3*((time m+2)/3)
  let q := compile (triples (10*d)) p
  have e : run s (time m)=build q (Twelve.pack d (result m x)) := by
    rw [show s=start (m++strip d) p x from rfl,part a,start_strip]
  have f : run r (time m)=build q (Twelve.pack d (result n y)) := by
    rw [show r=start (n++strip d) p y from rfl,v,part b,start_strip]
  have eq : Agree (run s (time m)) (run r (time m)) := by
    intro k
    rw [e,f,Control.left,Control.left]
  have g : Agree s r := earlier (t:=t) (by unfold t;omega)
    (blocks (by unfold t;omega) (by unfold t;omega) e)
    (blocks (by unfold t;omega) (by unfold t;omega) f) eq
  have l := g (j-(width m+12*d))
  dsimp only [s,r,start,FeedRail.shift] at l
  rw [(join m (strip d) p x).1,(join n (strip d) p y).1,
    (size d).1,←u,show -↑(j-(width m+12*d):Nat)-↑(width m+12*d:Nat)= -(j:Int) by omega,
    Control.left,Control.left] at l
  exact l

theorem nearby (m : Program) (d : Nat) (p q : Rail) (j : Nat) (hj : j<width m+12*d) :
    compile (m++strip d) p j=compile (m++strip d) q j := by
  apply Loop.extend (n:=0) (show Same p q 0 by intro i hi;omega)
  rw [(join m (strip d) p 0).1,(size d).1,Nat.add_zero]
  exact hj

end Rule30.Watched.Control.Motion.Quint.Space
