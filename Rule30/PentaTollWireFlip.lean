import Rule30.PentaTollWire
import Rule30.PentaTollRedirect

/-! A single replacement on the generated command bit leaves
the remaining program in place. All subsequent launches are
certified on the actual changed film, including its prior rows. -/
namespace Rule30.Penta.Toll.Wire
open Rule30.Two.Feedback hiding period
open Five (Held)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
open Binary (state)
set_option Elab.async false
variable {x y : Row} {d : Front} {s : Five.State} {b c : Bool} {i t : Nat}

def write (x : Row) (c : Bool) : Row := fun j => if j=site then c else x j
def date (i : Nat) := period*i+tick
def movie (x : Row) (i : Nat) (c : Bool) : Film := fun t =>
  if t<date i then run x t else run (write (run x (date i)) c) (t-date i)

theorem edited (x : Row) (i : Nat) (c : Bool) :
    movie x i c (date i)=write (run x (date i)) c := by
  rw [movie,if_neg (by omega),Nat.sub_self]
  rfl

theorem movie.resumes (l : date i≤t) (x : Row) (c : Bool) (u : Nat) :
    movie x i c (t+u)=run (movie x i c t) u := by
  rw [movie,movie,if_neg (by omega),if_neg (by omega),←run_add,
    show t+u-date i=t-date i+u by omega]

theorem replace (x : Row) (c : Bool) :
    Splice.set (drift x 10010 (-4620)) c=Fir.view (write (run x tick) c) (-4623) := by
  funext j
  simp only [Splice.identify]
  rw [Splice.edit,drift,Fir.view_run,Fir.view,Fir.view,←run_add,write,site]
  by_cases e : j= -1
  · rw [if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega),show -4620+(j-3)= -4623+j by omega]
  rfl

theorem accepted (h : Held x (tape d y) s) (a : d.val.action s=source b) (c : Bool) :
    Held (drift (write (run x tick) c) 52 (-4647)) (finish y) (Splice.Signal.after (some c)) := by
  have q := Splice.Signal.accept (offered h a) c
  rw [show Splice.Signal.armBit (some b) c=c by rfl,replace,frame] at q
  have e (v : Row) : drift (Fir.view v (-4623)) (13*4) (-6*↑(4:Nat))=
      drift v 52 (-4647) := by
    funext j
    rw [coordinate,Fir.view_run,Fir.view,coordinate]
    congr 1 <;> omega
  rwa [e] at q

theorem departure (h : Held x (tape d (gate (flight y))) s)
    (a : d.val.action s=source b) (c : Bool) :
    Boarding (drift (write (run x tick) c) 247 (-4740)) y (state c) := by
  have g := egress (y:=flight y) (done (accepted h a c))
  rw [more,more] at g
  exact g

theorem redirect {p : Program} {q r : Nat → Five.State} (h : Ready x p 0 (q 0))
    (g : Runs p 0 q) (e : p i=place d) (a : d.val.action (q i)=source b)
    (z : r 0=state c) (l : Runs p (i+1) r) :
    Redirect x (movie x i c) p q i (date i) r := by
  refine ⟨h,g,by unfold date depart tick;omega,?_,fun _ j _ => movie.resumes j _ _ _,?_,l⟩
  · intro j w
    rw [movie,if_pos w]
  have u := (h.after g i).installed
  rw [Nat.zero_add,e] at u
  rw [movie,if_neg (by unfold date depart tick;omega),date,run_add,
    show depart i-(period*i+tick)=247 by unfold depart tick;omega,z]
  exact departure (y:=supply p (i+1)) u a c

end Rule30.Penta.Toll.Wire
