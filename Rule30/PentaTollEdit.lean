import Rule30.PentaTollAction

/-! Write a single generated command bit at the same site in
any turn. The unmodified orbit is used up to the edit, the
ordinary rule everywhere afterwards. -/
namespace Rule30.Penta.Toll
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
open Gate (Action mount phase)
set_option Elab.async false
variable {x y : Row} {f : Action} {b d c : Bool} {i t : Nat}

def write (x : Row) (c : Bool) : Row := fun j => if j= -64 then c else x j
def cutAt (i : Nat) := period*i+143
def film (x : Row) (i : Nat) (c : Bool) : Film := fun t =>
  if t<cutAt i then run x t else run (write (run x (cutAt i)) c) (t-cutAt i)

theorem film.at (x : Row) (i : Nat) (c : Bool) :
    film x i c (cutAt i)=write (run x (cutAt i)) c := by
  rw [film,if_neg (by omega),Nat.sub_self]
  rfl

theorem film.resumes (l : cutAt i≤t) (x : Row) (c : Bool) (u : Nat) :
    film x i c (t+u)=run (film x i c t) u := by
  rw [film,film,if_neg (by omega),if_neg (by omega),←run_add,
    show t+u-cutAt i=t-cutAt i+u by omega]

theorem Gate.replacement (x : Row) (c : Bool) :
    Splice.set (drift x 130 (-60)) c=Fir.view (write (run x 143) c) (-63) := by
  funext j
  simp only [Splice.identify]
  rw [Splice.edit,drift,Fir.view_run,Fir.view,Fir.view,←run_add,write]
  by_cases e : j= -1
  · rw [if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega),show -60+(j-3)= -63+j by omega]

theorem Gate.accepted (h : Five.Held x (mount f b y) (phase (some d))) (c : Bool) :
    Five.Held (drift (write (run x 143) c) 52 (-87)) (output f y)
      (Splice.Signal.after (some c)) := by
  have q := Splice.Signal.accept (ready h) c
  rw [show Splice.Signal.armBit (some d) c=c by rfl,replacement,frame] at q
  have e : drift (Fir.view (write (run x 143) c) (-63)) (13*4) (-6*↑(4:Nat))=
      drift (write (run x 143) c) 52 (-87) := by
    funext j
    rw [coordinate,Fir.view_run,Fir.view,coordinate]
    congr 1 <;> omega
  rwa [e] at q

theorem Gate.departed (h : Five.Held x (mount f b (gate (flight y))) (phase (some d)))
    (c : Bool) :
    Boarding (drift (write (run x 143) c) 10127 (-4740)) y (phase (f (some c))) := by
  have q := act (accepted h c)
  have g := egress (y:=flight y) q
  rw [more,more] at g
  exact g

end Rule30.Penta.Toll
