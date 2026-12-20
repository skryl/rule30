import Rule30.TrackSpoolDuoStrikeBoard

/-! The branch selector itself stays on the same strip after
the one-cell edit. Thus the changed high bit is the one *used*
by the second command observer. -/
namespace Rule30.TrackSpool.Duo.Strike
open DoubleRelay.Bobbin Track
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 70000

theorem untouched {x : Row} {z : Int} {e i : Nat} {j : Int} (l : z-↑i<j) :
    edited x z e i (j+↑(Quad.date (e+1)))=
      run x (Quad.date (e+1)) (j+↑(Quad.date (e+1))) := by
  have same (a b : Row) (r : Int) (p : ∀k,r<k → a k=b k) (n : Nat)
      (k : Int) (u : r+↑n<k) : run a n k=run b n k := by
    induction n generalizing k with
    | zero => exact p k (by omega)
    | succ n ih =>
      rw [run,run,Rule30.step,Rule30.step,ih (k-1) (by omega),ih k (by omega),ih (k+1) (by omega)]
  rw [←timing,run_add,edited]
  apply same _ _ (z-↑i+↑(Quad.Cut.age true e))
  · intro k p
    rw [Quad.Cut.edit,Window.setAt,if_neg (by omega)]
  omega

variable {α : Type} (a : Alphabet α) (c : Controller α)

def branchBit (y : Row) (z : Int) (n : Nat) :=
  (prior a c y (base a c n 2) z n).broadcast

def answer (y : Row) (z : Int) (n : Nat) :=
  let s := base a c n 2
  (current a c y s z n (prior a c y s z n)).broadcast

variable {a c} {x : Row} {z : Int} {v : List (Sym α)} {i : Nat} {g : Bool}

theorem stays (d : Installed a c x z v)
    (k : Quad.Cut.Changed true zero (record a c g v) i (scan (action a c g) zero v))
    (l : i<(record a c g v).length) :
    branchBit a c (altered a c g x z v i) z v.length=
    branchBit a c (run x (base a c v.length 2)) z v.length := by
  simp only [branchBit,prior]
  cases g
  · have p := flip false d false k l
    rw [Bool.xor_false] at p
    exact p
  have p : z-↑((header a c true v).length+i)<finish a (radius a c) (z-8) v.length-↑(40:Nat) := by
    rw [finish,header,if_pos rfl,List.length_append,List.length_append,(Quad.start _).1,
      record,total,show separator.length=53 from rfl]
    omega
  simp only [cursor,atStrip,Bool.false_eq_true,↓reduceIte,altered]
  have t : base a c v.length 2=Quad.date (extent a c v.length+1+1) := rfl
  rw [t]
  exact untouched (x:=x) (e:=extent a c v.length+1) p

theorem changes (d : Installed a c x z v)
    (b : branchBit a c (run x (base a c v.length 2)) z v.length=g)
    (k : Quad.Cut.Changed true zero (record a c g v) i (scan (action a c g) zero v))
    (l : i<(record a c g v).length) :
    answer a c (altered a c g x z v i) z v.length=
      (!answer a c (run x (base a c v.length 2)) z v.length) := by
  have f (y : Row) : answer a c y z v.length=
      cursor y (base a c v.length 2) z a c v.length (branchBit a c y z v.length) true := rfl
  simp only [f,stays d k l,b,flip g d true k l,Bool.xor_true]

end Rule30.TrackSpool.Duo.Strike
