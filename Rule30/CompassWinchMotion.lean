import Rule30.CompassWinchAlarm

/-!
The speed bound uses only the width of the installed header. All continuous
charges in the observer are in units of seven substeps, with single
substeps on the long multiplication clocks. The ordinary times of all
reads, surveys, returns and commands increase along this one path.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (budget body production)
open CTS (Program)
open Trident (Step Read Bank)
open ForwardBounce (Desk)
open ForwardLocal (now)
open ForwardSlice (Device device)
open ForwardTandem (item)

def denominator (d : Nat) : Int := 7*(8+2*(2^d:Nat))

theorem velocity (p : Program) (k : Nat) (bit : Bool) (x v : Int)
    (a : -56≤v) (b : v≤7*(6+↑(body (item (device p) (Queue.phase p k).val bit)))) :
    let C := denominator (width p);
    -1≤(x+v)/C-x/C ∧ (x+v)/C-x/C≤1 ∧ 0≤(x+v)%C ∧ (x+v)%C<C := by
  have g := Queue.enough p (Queue.phase p k)
  have z : Queue.width p≤width p := by
    rw [width,Queue.length]
    exact Nat.le_mul_of_pos_right _ p.positive
  have l := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=Queue.signals (p.rules (Queue.phase p k))))
    (Nat.pow_le_pow_right (by decide : 0<2)
      (show (Queue.signals (p.rules (Queue.phase p k))).log2+1≤width p by omega))
  rw [ForwardTandem.instruction,production] at b
  unfold Queue.signals at l
  apply speed
  · unfold denominator;omega
  · unfold denominator;omega
  · unfold denominator
    cases bit <;> simp [body] at b <;> omega

variable {d i t : Nat} {a b c : Desk} {u v z : Bank} {bit : Option Bool}

def Trip (d : Nat) (a b : Desk) :=
  a.time<b.time ∧ a.lag≤b.lag ∧
    now d b=now d a+(b.lag-a.lag)+budget d (b.time-a.time)

theorem trip (f : a.time<b.time) (g : a.lag≤b.lag) : Trip d a b := by
  refine ⟨f,g,?_⟩
  have z := ForwardDuet.times d a.time (b.time-a.time)
  rw [Nat.add_sub_of_le (Nat.le_of_lt f)] at z
  unfold now
  omega

theorem Trip.trans (f : Trip d a b) (g : Trip d b c) : Trip d a c :=
  trip (Nat.lt_trans f.1 g.1) (Nat.le_trans f.2.1 g.2.1)

theorem Trip.later (f : Trip d a b) : now d a<now d b := by
  have l := ForwardLocal.less d f.1
  have k := f.2.1
  unfold now
  omega

theorem StepRight (f : Step d a u b v i) :
    Trident.Run a.scene u (b.lag-a.lag) (budget d (b.time-a.time)) b.scene v := by
  have k := step_forward f
  obtain ⟨m,n,r,h,g,_⟩ := f
  have z := ForwardDuet.times d a.time (b.time-a.time)
  rw [Nat.add_sub_of_le k] at z
  rwa [show b.lag-a.lag=m by omega,show budget d (b.time-a.time)=n by omega]


theorem StepLag (f : Step d a u b v i) : a.lag≤b.lag := by
  obtain ⟨_,_,_,h,_⟩ := f
  omega

theorem ReadLag (f : Read d a u bit b v) : a.lag≤b.lag := by
  cases f with
  | one f => exact StepLag f
  | zero f g | empty f g => exact Nat.le_trans (StepLag f) (StepLag g)

theorem Survey.lag (f : Survey d a u b v i) : a.lag≤b.lag := by
  induction f with
  | last q => exact ReadLag q
  | next q _ ih => exact Nat.le_trans (ReadLag q) ih

theorem Pause.moves (f : Pause d a t b) : a.time≤b.time ∧ a.lag=b.lag ∧ now d a+t=now d b := by
  obtain ⟨r,g,_⟩ := f
  have k : a.time≤b.time := by
    by_cases l : b.time<a.time
    · have := ForwardLocal.less d l;omega
    omega
  exact ⟨k,g.symm,by unfold now;omega⟩

theorem Write.moves {w : Pulse.Word} (g : Write d w a u c z) :
    a.time≤c.time ∧ a.lag≤c.lag := by
  cases g with
  | idle => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | put _ f q =>
    obtain ⟨_,_,_,_,h,l,_⟩ := f
    obtain ⟨_,_,_,_,_,_,q⟩ := q
    obtain ⟨r,k,_⟩ := q.moves
    exact ⟨Nat.le_trans h.forward (Nat.le_trans (step_forward l) r),
      Nat.le_trans h.lag (Nat.le_trans (StepLag l) (Nat.le_of_eq k))⟩

theorem Good.trip {p : Program} {w : Pulse.Word} (g : Good p w a u)
    (f : Read (width p) a u bit b v) : Trip (width p) a b := by
  obtain ⟨_,h,j0⟩ := g
  obtain ⟨_,k0,_⟩ := j0.read' f
  obtain ⟨q,_⟩ := h.read (fast p w) k0
  apply Winch.trip _ (ReadLag f)
  cases q with
  | one k => exact (ForwardLocal.travel k).2.1
  | zero k j | empty k j =>
    exact Nat.lt_trans (ForwardLocal.travel k).2.1 (ForwardLocal.travel j).2.1

theorem Command.moves {p : Program} {w : Pulse.Word} {f : CTS.Config p}
    {x y : State} (a : Tracks w x f) (g : Command (width p) (device p) x y) :
    Trip (width p) x.pair y.pair ∧ now (width p) x.pair<now (width p) y.pair := by
  obtain ⟨_,_,_,q,h,_⟩ := g
  have r := a.2.1.trip q
  have j : Trip (width p) x.pair y.pair :=
    trip (Nat.lt_of_lt_of_le r.1 h.moves.1) (Nat.le_trans r.2.1 h.moves.2)
  exact ⟨j,j.later⟩

end Rule30.Rotor.Front.Pair.Compass.Winch
