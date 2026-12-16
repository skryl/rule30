import Rule30.DoubleRelayBobbinTrackPulseGapIdle

/-! A fixed-size operation with one pulse position for each operand.
The primary at offset 39 reads the first operand. At offset 78 the
presence or absence of a second marker reports a two-input operation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

abbrev Pair := Bool × Bool
abbrev Stock := Nat → Option Pair

def start (n : Nat) := 500*n+410
def left (q : Pair) := 18+q.1.toNat
def right (q : Pair) := 57+3*q.2.toNat
abbrev port (q : Pair) (u : Nat) :=
  u=0 ∨ u=left q ∨ u=39 ∨ u=right q ∨ u=78

def request (w : Stock) (t : Nat) : Bool :=
  (w (t/500)).any fun q => decide (410≤t%500 ∧ port q (t%500-410))

variable {w : Stock} {s t n u : Nat} {q : Pair}

theorem small (h : port q u) : u≤78 := by
  unfold port left right at h
  have : q.1.toNat≤1 := by cases q.1 <;> decide
  have : q.2.toNat≤1 := by cases q.2 <;> decide
  omega

theorem ask (w : Stock) (t : Nat) :
    request w t=true ↔ ∃n q u,w n=some q ∧ port q u ∧ t=start n+u := by
  constructor
  · unfold request
    cases e : w (t/500) with
    | none => intro h; contradiction
    | some q =>
      intro h
      have a : 410≤t%500 ∧ port q (t%500-410) := of_decide_eq_true h
      exact ⟨_,_,_,e,a.2,by unfold start;omega⟩
  rintro ⟨n,q,u,g,h,rfl⟩
  have := small h
  unfold request
  rw [show (start n+u)/500=n by unfold start;omega,g]
  apply decide_eq_true
  rw [show (start n+u)%500-410=u by unfold start;omega]
  exact ⟨by unfold start;omega,h⟩

def plan (w : Stock) : Plan where
  ask := request w
  pair := true
  apart := by
    intro s t a b e
    obtain ⟨i,p,u,g,h,rfl⟩ := (ask w s).mp a
    obtain ⟨j,q,v,k,l,rfl⟩ := (ask w t).mp b
    have := small h
    have := small l
    unfold start at *
    by_cases z : i=j
    · subst j
      rw [g] at k
      have := Option.some.inj k
      subst q
      have : p.1.toNat≤1 := by cases p.1 <;> decide
      have : p.2.toNat≤1 := by cases p.2 <;> decide
      unfold port left right at h l
      omega
    omega

theorem issue (g : w n=some q) (h : port q u) : (plan w).ask (start n+u)=true :=
  (ask w _).mpr ⟨n,q,u,g,h,rfl⟩

theorem quiet (w : Stock) (n : Nat) (a : 500*n+5≤s) (b : s<start n) :
    (plan w).clock s=true := by
  cases e : (plan w).clock s with
  | true => rfl
  | false =>
    have f (i : Nat) (l : i≤s) (r : s≤i+8) (g : (plan w).ask i=true) : False := by
      obtain ⟨j,q,u,_,m,e⟩ := (ask w _).mp g
      have := small m
      unfold start at *
      omega
    rcases Plan.fire.mp e with h|⟨i,_,h,z⟩
    · exact False.elim (f s (by omega) (by omega) h)
    exact False.elim (f i (by omega) (by omega) h)

def signal (q : Pair) (u : Nat) :=
  !(decide (port q u) || decide (8≤u ∧ port q (u-8)))

theorem clock (g : w n=some q) (r : u<90) :
    (plan w).clock (start n+u)=signal q u := by
  have f (k : Nat) (l : k<90) :
      (plan w).ask (start n+k)=decide (port q k) := by
    change request w _=_
    rw [request,show (start n+k)/500=n by unfold start;omega,g]
    have a : 410≤(start n+k)%500 := by unfold start;omega
    simp [a,show (start n+k)%500-410=k by unfold start;omega]
  rw [Plan.clock,Plan.retry,f u r,signal]
  have a : 8≤start n+u := by unfold start;omega
  by_cases h : 8≤u
  · rw [show start n+u-8=start n+(u-8) by omega,f _ (by omega)]
    simp [a,h,show (plan w).pair=true by rfl]
  have z : (plan w).ask (start n+u-8)=false := by
    change request w _=_
    rw [request,show (start n+u-8)/500=n by unfold start;omega,g]
    simp [show ¬410≤(start n+u-8)%500 by unfold start;omega]
  simp [z,h]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
