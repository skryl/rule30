import Rule30.QueueDialCorridor

/-! One receiver detects a packet autonomously. Its complete trace
can be silenced at any of the specified contacts on one passing ray.
The delivery and all veto dates use the same initial row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three)
open Watched.Control.Seven.Edge.Sound

def span (T R : Nat) := T+15+13*R
def origin (T R : Nat) := (41:Int)*↑(span T R)
def arrival (T R : Nat) := T+129*span T R
def ready (x : Row) (T R : Nat) := Tower.Sentry.Canal.Pulse (run x T) (origin T R)

variable {x : Row} {T R : Nat} (p : ready x T R)
include p

private theorem early :
    Lower (run x T) (Latch.origin T (13*R)) 8 := by
  have w := links p.1 10
  rw [show origin T R-41*↑(10:Nat)=Latch.origin T (13*R) by
    unfold origin span Latch.origin Latch.distance Tower.Sentry.Canal.site;omega] at w
  exact w.phase (by decide)

theorem margin : Lower x (533*↑R) 0 := by
  have u := Latch.initial (early p)
  rw [show Tower.Sentry.Canal.site (13*R)=533*↑R by unfold Tower.Sentry.Canal.site;omega] at u
  exact u

theorem lowerZero : Lower x 0 0 := by
  have u := links (margin p) (13*R)
  rw [show (533:Int)*↑R-41*↑(13*R:Nat)=0 by omega] at u
  exact u.phase (by omega)

theorem firstPair : Watched.Control.First x (arrival T R) := by
  have u := (Tower.Sentry.Canal.Pulse.arrival p (span T R)).1
  rw [show origin T R-41*↑(span T R)=0 by unfold origin;omega] at u
  refine ⟨(atZero _).mpr (by rw [arrival,run_add];exact u.1),?_⟩
  intro i l
  by_cases a : i≤T
  · exact Latch.before (early p) _ a
  rw [show i=T+(i-T) by omega,run_add,atZero]
  exact u.2 _ (by unfold arrival at l;omega)

theorem firstAlarm : Port.Vertical.first (three x) (arrival T R+1) := by
  have a : arrival T R%13=11 := by unfold arrival span;omega
  have b := failure (lowerZero p) (firstPair p) a (by unfold arrival span;omega)
  exact (Port.Vertical.missing b (by omega)).1

omit p
def trialAt (x : Row) (t : Nat) (z : Int) (i : Nat) :=
  if i<t then column x i else column (Tower.trial (run x t) z false) (i-t)

include p

theorem pass {d k : Nat} (l : deep d k) (r : d≤R) :
    let t:=T+elapsed d k
    let z:=origin T R-↑d+↑(elapsed d k)
    t<arrival T R ∧ run x t z=true ∧
    (∀ i,trialAt x t z i=Tower.Sentry.Canal.clock i) ∧
    ∀i,¬triple (trialAt x t z) i := by
  let t := T+elapsed d k
  let z := origin T R-↑d+↑(elapsed d k)
  have a := valid d k l
  have h : distance d k<span T R := by unfold span;omega
  have u : t<arrival T R := by unfold t arrival;omega
  obtain ⟨v,q⟩ := veto d k p l
  have e : Off (Tower.trial (run x t) z false) (41*↑(span T R-distance d k:Nat)) := by
    rw [show 41*↑(span T R-distance d k:Nat)=socket (origin T R) d k by
      unfold socket origin;omega]
    unfold z t
    rw [reaches d k l,run_add]
    exact q
  have c : ∀i,trialAt x t z i=Tower.Sentry.Canal.clock i := by
    have quiet : Watched.Control.Seven.Edge.Sound.Quiet x t :=
      fun i hi => (firstPair p).2 i (by omega)
    have basis := quiet.lower (lowerZero p)
    have y : Lower (Tower.trial (run x t) z false) 0 t := by
      intro i
      have g : 0<z := by unfold z;rw [reaches d k l];unfold socket origin;omega
      rw [Tower.trial,if_neg (by omega)]
      exact basis i
    intro i
    by_cases s : i<t
    · rw [trialAt,if_pos s,column]
      exact (Watched.Control.Seven.Edge.Sound.Quiet.lower
        (show Watched.Control.Seven.Edge.Sound.Quiet x i from
          fun j hj => quiet _ (by omega)) (lowerZero p)).current
    rw [trialAt,if_neg s,column]
    have b (n : Nat) : Lower (run (Tower.trial (run x t) z false) n) 0 (t+n) := by
      induction n with
      | zero => exact y
      | succ n ih =>
        have o := e (span T R-distance d k) n
        rw [Int.sub_self] at o
        exact ih.next o
    have m := (b (i-t)).current
    rw [show t+(i-t)=i by omega] at m
    exact m
  refine ⟨u,by rw [run_add];exact v,c,?_⟩
  intro i
  rintro ⟨s,rfl,a,b,f⟩
  change trialAt x t z s=false at a
  change trialAt x t z (s+1)=false at b
  change trialAt x t z (s+2)=false at f
  rw [c] at a b f
  have g : ∀ m:Fin 13,Tower.Sentry.Canal.clock m.val=false →
      Tower.Sentry.Canal.clock (m.val+1)=false → Tower.Sentry.Canal.clock (m.val+2)≠false :=
    by decide +kernel
  have j := g ⟨s%13,by omega⟩
  simp only [Tower.Sentry.Canal.clock,Nat.mod_mod,
    show (s%13+1)%13=(s+1)%13 by omega,
    show (s%13+2)%13=(s+2)%13 by omega] at j
  exact j a b f

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
