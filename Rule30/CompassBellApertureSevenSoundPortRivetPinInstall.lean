import Rule30.CompassBellApertureSevenSoundPortRivetPinClock

/-! Mount the panel below any chosen right-moving frontier.
The entire frontier and everything above it are unmodified up
to and including the row of submission. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin

def install (t n : Nat) (x : Row) := Latch.fit x t (site t n-1) (panel (base t n))
def align (x : Row) (d : Int) (t n : Nat) : Row := fun i=>x (i-site t n+d)
def sample (x : Row) (d : Int) (t n : Nat) := install t n (align x d t n)

variable {x y : Row} {t n : Nat} {d : Int}

theorem installed (t n : Nat) (x : Row) : Prepared (install t n x) t n := by
  intro i l
  have q := congrFun (Latch.fitted x t (site t n-1) (panel (base t n))).1 i
  exact q.trans (if_pos (by unfold site;omega))

theorem above (x : Row) (t n u : Nat) (l : u≤t) (i : Int)
    (g : site t n-↑t+↑u≤i) : run (install t n x) u i=run x u i :=
  (Latch.fitted x t (site t n-1) (panel (base t n))).2 u l i (by omega)

theorem aligned (x : Row) (d : Int) (t n u : Nat) (i : Int) :
    run (align x d t n) u i=run x u (i-site t n+d) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1-site t n+d=i-site t n+d-1 by omega,show i+1-site t n+d=i-site t n+d+1 by omega]

theorem frontier (x : Row) (d : Int) (t n u : Nat) (l : u≤t) (i : Int) (g : d-↑t+↑u≤i) :
    run (sample x d t n) u (i-d+site t n)=run x u i := by
  rw [sample,above _ _ _ _ l _ (by omega),aligned,show i-d+site t n-site t n+d=i by omega]

theorem submit (x : Row) (d : Int) (t n : Nat) :
    run (sample x d t n) t (site t n)=run x t d := by
  simpa using frontier x d t n t (by omega) d (by omega)

theorem east (a : ∀i>d,x i=y i) (t : Nat) (i : Int) (g : d+↑t<i) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact a i (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem invert (x : Row) (d : Int) (t : Nat) :
    run (Sentry.flip x d) t (d+↑t)=(!run x t (d+↑t)) := by
  have a : ∀i>d,Sentry.flip x d i=x i := by
    intro i l
    simp [Sentry.flip,Tower.trial,show i≠d by omega]
  induction t with
  | zero => simp [run,Sentry.flip,Tower.trial]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,east a t _ (by omega : d+↑t<d+↑(t+1:Nat)),
      east a t _ (by omega : d+↑t<d+↑(t+1:Nat)+1),show d+↑(t+1:Nat)-1=d+↑t by omega,ih]
    simp [localRule]

theorem diagnostic (x : Row) (d : Int) (t n : Nat) :
    run (sample (Sentry.flip x (d-↑t)) d t n) t=
      Sentry.flip (run (sample x d t n) t) (site t n) := by
  funext i
  rcases (show i<site t n ∨ i=site t n ∨ i>site t n by omega) with a|a|a
  · conv => rhs;rw [Sentry.flip,Tower.trial,if_neg (by omega)]
    exact ((installed t n (align (Sentry.flip x (d-↑t)) d t n)) i a).trans (((installed t n (align x d t n)) i a).symm)
  · subst i
    conv => rhs;rw [Sentry.flip,Tower.trial,if_pos rfl]
    rw [submit,submit]
    simpa using invert x (d-↑t) t
  have e : ∀j>d-↑t,Sentry.flip x (d-↑t) j=x j := by
    intro j g
    rw [Sentry.flip,Tower.trial,if_neg (by omega)]
  conv => rhs;rw [Sentry.flip,Tower.trial,if_neg (by omega)]
  rw [sample,sample,
    above _ _ _ _ (by omega) _ (by omega),above _ _ _ _ (by omega) _ (by omega),
    aligned,aligned,east e _ _ (by omega)]

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
