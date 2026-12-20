import Rule30.HiddenFollowPhaseTapInput

/-!
On the ordinary orbit a single generated value is available at
each of infinitely many fixed spacetime positions. Overwriting any
one of these cells changes the subsequent readings exactly, regardless
of the previous history. The overwrite is a causal test only.
-/
namespace Rule30.HiddenFollow.Phase.Tap
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def time (n : Nat) := 1909+1776*n
def site (n : Nat) : Int := -503-612*↑n

variable {x y : Row} {j k : Int} {d : Bool} {t : Nat}

private theorem move {p : Nat} {v : List Bool} (h : Cold x j p v)
    (e : ∀ i, x i=y (i+k)) : Cold y (j+k) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold] at h ⊢
    rw [show j+k-↑(span b)=j-↑(span b)+k by omega]
    refine ⟨fun i l => ?_,ih h.2⟩
    rw [show j-↑(span b)+k+↑i=j-↑(span b)+↑i+k by omega,←e]
    exact h.1 i l

theorem Ready.physical (h : Ready (frame x t) j d) : Ready (run x t) (j+↑t) d := by
  have e : Fir.view (frame x t) j=Fir.view (run x t) (j+↑t) := by
    funext i
    rw [Fir.view,frame,Fir.view,show j+↑t+i=j+i+↑t by omega]
  refine ⟨?_,fun n => move (h.2 n) (fun _ => rfl)⟩
  obtain ⟨s,u⟩ := h.1
  rw [e] at u
  exact ⟨s,u⟩

theorem Ready.later (h : Ready x (site t-519) d) (n : Nat) :
    Ready (run x (1776*n)) (site (t+n)-519) d := by
  have z := (h.repeat n).physical
  rw [show site t-519-2388*↑n+↑(1776*n:Nat)=site (t+n)-519 by unfold site;omega] at z
  exact z

theorem Ready.here (h : Ready x (j-519) d) : x j=d := by
  simpa using h.raw

theorem Ready.assign (h : Ready x (j-519) d) (b : Bool) :
    Ready (put x j b) (j-519) b := by
  simpa using h.write b

theorem generated (a b c : Bool) (n : Nat) :
    Ready (run (load a b c) (time n)) (site n-519) (!((a || b) && c)) := by
  obtain ⟨h,r⟩ := loaded a b c
  have z := (boot h r).repeat n
  rw [←Ruler.add] at z
  have g := z.physical
  rw [show (-2931:Int)-2388*↑n+↑(1909+1776*n:Nat)=site n-519 by unfold site;omega] at g
  exact g

theorem orbit (a b c : Bool) :
    let x := load a b c
    x 13=a ∧ x (-133)=b ∧ x (-400)=c ∧
    run x 155 0=(a || b) ∧ run x 375 0=(run x 155 0 && c) ∧
    ∀ n, run x (time n) (site n)=(!run x 375 0) := by
  have h := Bridge.upper (loaded a b c).1
  obtain ⟨u,v,w⟩ := Loop.Refire.Station.inputs h
  obtain ⟨g,k⟩ := Loop.Refire.Station.station h
  refine ⟨u,v,w,g,k,fun n => ?_⟩
  rw [k,g]
  exact (generated a b c n).here

/-- A single reassignment at any return controls every later return.
The ordinary orbit in `orbit` has no intervention. -/
theorem causal (a b c d : Bool) (n m : Nat) :
    run (put (run (load a b c) (time n)) (site n) d) (1776*m) (site (n+m))=d :=
  (((generated a b c n).assign d).later m).here

end Rule30.HiddenFollow.Phase.Tap
