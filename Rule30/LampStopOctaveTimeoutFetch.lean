import Rule30.LampStopOctaveTimeout
import Rule30.GridRevisitPhaseForkScript

/-!
The zero decision is a live phase input to the ordinary conditional
load instructions. At a fixed time and site the outgoing test result
is an ordinary Rule 30 cell. A diagnostic change to just that cell
reroutes the load and its 34-tick charge on the same later layout.
-/
namespace Rule30.LampStop.Octave.Timeout
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter
open Fork.Fetch hiding install west
open HiddenTile.Relay (put)
open Ruler (frame)

def decision (late : Bool) (k : Nat) (d : Bool) := if k=0 then !late && d else late

def port (j : Int) (T : Nat) := j+↑T-1194
def mount (b : Bool) (j : Int) (p T : Nat) (v : List Job) (y : Row) :=
  prepare b j p T (place y (port j T) 31 v)

variable {x y : Row} {j : Int} {p k T : Nat} {b d : Bool} {e : Job} {v : List Job}

theorem align (a : Signal x j p (T+34*k) d) : (p+T)%34=18%34 := by
  have u := a.2.2
  cases d <;> simp only [Fork.out,Fork.lag,State.phase,if_true,Bool.false_eq_true,if_false] at u <;>
    omega

theorem issued (h : ∀i,i<j → x i=install b j y i) (a : Signal x j 18 (34*k) d) :
    Signal x (j-1194) 31 871 (decision b k d) := by
  by_cases z : k=0
  · subst k
    cases d
    · have r := high (expose h) a
      cases b <;> exact r
    have r := low (expose h) a
    cases b <;> exact r
  rw [decision,if_neg z]
  have r := late (expose h) (fun i l => a.1 i (by omega))
  cases b <;> exact r

theorem emit (h : ∀i,i<j → x i=prepare b j p T y i)
    (a : Signal x j p (T+34*k) d) :
    Signal (run x T) (port j T) 31 871 (decision b k d) ∧
    ∀i,i<port j T → run x T i=y i := by
  have g := ready h (fun i l => a.1 i (by omega))
  have f := align a
  rw [Signal,Nat.add_assoc] at a
  exact ⟨issued g.1 (Wheel.move a f),g.2⟩

/-- Absence of any pulse through the end of the grace period is
sufficient for the late branch. The rest of the orbit is unrestricted. -/
theorem expired (h : ∀i,i<j → x i=prepare b j p T y i)
    (v : Idle x j p (T+34)) (e : (p+T)%34=18%34) :
    Signal (run x T) (port j T) 31 871 b ∧
    ∀i,i<port j T → run x T i=y i := by
  have g := ready h (fun i l => v i (by omega))
  have a : Idle (run x T) (j+↑T) 18 34 := by
    intro i l
    obtain ⟨q,w,u⟩ := (v (T+i) (by omega)).rephase (q:=18+i) (by omega)
    refine ⟨q,?_,u⟩
    intro r m
    have z := w r m
    rwa [frame,run_add,show j+↑r+↑(T+i:Nat)=j+↑T+↑r+↑i by omega] at z
  have r := late (expose g.1) a
  exact ⟨by cases b <;> exact r,g.2⟩

theorem launchChain (h : ∀i,i<j → x i=mount b j p T v y i)
    (a : Signal x j p (T+34*k) d) :
    Chain (run x T) (port j T) 31 v ∧
    Signal (run x T) (port j T) 31 871 (decision b k d) ∧
    ∀i,i<port j T-↑(space v) → run x T i=y i := by
  obtain ⟨f,u⟩ := emit h a
  refine ⟨(placed y _ _ _).congr (fun i l => (u i l).symm),f,?_⟩
  intro i l
  have lt : i<port j T := by omega
  rw [u i lt,untouched _ _ _ _ _ l]

theorem submit (h : ∀i,i<j → x i=mount b j p T v y i)
    (a : Signal x j p (T+34*k) d) :
    Signal (run x T) (port j T-↑(space v)) (31+13*v.length)
      (871+elapsed (decision b k d) v) (value (decision b k d) v) ∧
    ∀i,i<port j T-↑(space v) → run x T i=y i := by
  obtain ⟨f,u,r⟩ := launchChain h a
  exact ⟨f.arrive u,r⟩

def site (j : Int) (T : Nat) := port j T-1194+519+1371

theorem live (h : ∀i,i<j → x i=mount b j p T (e::v) y i)
    (a : Signal x j p (T+34*k) d) :
    Ready (frame (run x T) 1371) (port j T-1194) (decision b k d) e v ∧
    run x (T+1371) (site j T)=decision b k d := by
  obtain ⟨f,u,_⟩ := launchChain h a
  have r := f.enter u
  exact ⟨r,by rw [run_add];exact r.1.raw⟩

theorem edited (h : ∀i,i<j → x i=mount b j p T (e::v) y i)
    (a : Signal x j p (T+34*k) d) (c : Bool) :
    Signal (put (frame (run x T) 1371) (port j T-1194+519) c)
      (port j T-1194-↑e.size) 531 (e.cost c-500) (e.eval c) :=
  ((live h a).1.write c).send

end Rule30.LampStop.Octave.Timeout
