import Rule30.ForwardLoomBeaconStream

/-! At one designated tick a diagnostic copy complements just
one site. The comparison of the oscillator includes every tick
of its history, including those before the change. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower
open Sentry (Canal.Lower)
open Sentry.Canal.Compare (base)
open Watched.Control.Seven.Edge.Sound (face beat normal disturbed)
open Watched.Control.Seven.Edge.Sound.Port (West wall)

def testRun (x : Row) (n s : Nat) (i : Int) (t : Nat) :=
  if t<epoch n+s then run x t else run (edit x n s i) (t-(epoch n+s))

def Stable (y : Nat → Row) := ∀t,face (y t)=beat t
def FailedAt (y : Nat → Row) (d : Nat) :=
  (∀t<d,face (y t)=beat t) ∧ beat d=(false,false,true,true) ∧
    face (y d)=(false,false,true,false)

variable {x y : Row} {n s r d t : Nat} {i : Int}

theorem later (e : epoch n+s≤t) :
    testRun x n s i t=run (edit x n s i) (t-(epoch n+s)) := if_neg (by omega)

theorem future (x : Row) (n s : Nat) (i : Int) (k : Nat) :
    testRun x n s i (epoch n+s+k)=run (edit x n s i) k := by
  rw [later (by omega),Nat.add_sub_cancel_left]

theorem Past.calibrated (a : Past x n) (hi : 0≤i) (l : s≤98) (e : t≤epoch n+98) :
    Sentry.Canal.Lower (testRun x n s i t) 0 t := by
  by_cases q : t<epoch n+s
  · rw [testRun,if_pos q]
    exact ((a.guard e).trim (by decide)).copy (wall t)
  have h : West (run x (epoch n+s)) (edit x n s i) 435 := by
    intro j hj
    have r := room n
    have u := (distance n).1
    rw [edit,Sentry.flip,trial,if_neg (by omega)]
  let k := t-(epoch n+s)
  have m := ((a.guard (t:=epoch n+s) (by omega)).trans h).move k
  rw [←run_add,show epoch n+s+k=t by unfold k;omega] at m
  rw [later (by omega)]
  exact (m.trim (by unfold k;omega)).copy (wall t)

theorem consistent (h : Sentry.Canal.Lower y 0 s)
    (l : ∀r<t,¬Watched.alarm.fires (run y r)) :
    Sentry.Canal.Lower (run y t) 0 (s+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [show s+(t+1)=s+t+1 by omega]
    exact (ih (fun i q => l _ (by omega))).next (mt (Sentry.Canal.atZero _).mpr (l _ (by omega)))

theorem Past.monitored (a : Past x n) (hi : 0≤i) (l : s+r≤98)
    (h : ∀k<d,¬Watched.alarm.fires (run (run (edit x n s i) r) k))
    (e : t≤epoch n+s+r+d) :
    Sentry.Canal.Lower (testRun x n s i t) 0 t := by
  by_cases q : t<epoch n+s+r
  · exact a.calibrated hi (by omega) (by omega)
  have b := a.calibrated (t:=epoch n+s+r) (s:=s) hi (by omega) (by omega)
  rw [future] at b
  let k := t-(epoch n+s+r)
  rw [show t=epoch n+s+r+k by unfold k;omega,
    show testRun x n s i (epoch n+s+r+k)=run (run (edit x n s i) r) k by
      rw [Nat.add_assoc (epoch n+s) r k,future,run_add]]
  exact consistent b (fun j u => h _ (by unfold k at u;omega))

theorem Past.unbroken (a : Past x n) (hi : 0≤i) (l : s+r≤98)
    (h : Quiet (run (edit x n s i) r)) : Stable (testRun x n s i) :=
  fun t => normal (a.monitored hi l (d:=t) (fun k _ u => h ⟨_,u⟩) (by omega))

theorem Past.changed (a : Past x n) (hi : 0≤i) (l : s+r≤98)
    (h : Sent (run (edit x n s i) r) n d) (e : (s+r+d)%13=11) :
    FailedAt (testRun x n s i) (epoch n+s+r+lag n d+1) := by
  have m := a.monitored hi l h.1.2 (t:=epoch n+s+r+lag n d) (by omega)
  have u : (epoch n+s+r+lag n d)%13=11 := by unfold epoch lag;omega
  refine ⟨fun j q => normal (a.monitored hi l h.1.2 (by omega)),?_,?_⟩
  · simp only [beat,Sentry.Canal.ground,Sentry.Canal.field,show
      (epoch n+s+r+lag n d+1)%13=12 by omega]
    rfl
  rw [show epoch n+s+r+lag n d=epoch n+s+(r+lag n d) by omega,future,run_add] at m
  rw [show epoch n+s+r+lag n d+1=epoch n+s+(r+lag n d+1) by omega,future,run,run_add]
  exact disturbed m h.1.1 (by omega)

end Rule30.ForwardLoom.Beacon
