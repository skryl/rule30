import Rule30.LampStopOctaveMeterFineProof

/-!
A fixed full-word alarm with a nine-tick rejection margin. The same
western installation accepts either incoming data bit, every later
arrival and the absent case. One unary function controls whether the
on-time pulse is accepted. The pattern occurs exactly once on success.
-/
namespace Rule30.LampStop.Octave.Meter.Fine
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter.Delay
open Wander (Cmd space time value)
open Tally (mark)

def pad (A : Nat) := A/612
def route (A : Nat) (a : Unary.Op) := Shield.guard (pad A)++[Cmd.op a,.op .invert]
def date (A : Nat) := A+500+1776*pad A+7484
def port (A : Nat) : Int := 2657-↑A+612*↑(pad A)
def plate (A : Nat) (a : Unary.Op) (P : Nat := 24) := terminal (port A) (date A) (route A a) P

abbrev Ready (x : Row) (A : Nat) (a : Unary.Op) (P : Nat := 24) :=
  Receiver x (port A) (date A) (route A a) P

theorem costs (A : Nat) (a : Unary.Op) (d : Bool) :
    space (route A a)=2388*pad A+9966 ∧ time d (route A a)=1776*pad A+7484 ∧
    value d (route A a)=(!a.apply d) := by
  obtain ⟨m,_,g,t,_⟩ := Wander.algebra d (Shield.guard (pad A)) [.op a,.op .invert]
  obtain ⟨r,s,k⟩ := Watch.warm d (pad A)
  rw [route,m,g,t,r,s,k]
  exact ⟨rfl,rfl,rfl⟩

theorem bounded (A : Nat) : 2046≤port A ∧ port A≤2657 := by
  unfold port pad
  omega

variable {x : Row} {A t P : Nat} {a : Unary.Op} {s : State}

theorem installed (h : ∀i,i<port A → x i=plate A a P i) : Ready x A a P := by
  refine ⟨h,?_,by have := bounded A;omega⟩
  rw [(costs A a true).1]
  unfold port date
  omega

theorem instant (h : Ready x A a P) (p : Bridge.Arrival x (port A) P s t)
    (l : t+mark s=A+500) (n : Nat) :
    detector.fires (run x n) ↔ n=date A ∧ a.apply (Tap.value s)=true := by
  obtain ⟨_,b,c⟩ := costs A a (Tap.value s)
  have e : t+mark s+time (Tap.value s) (route A a)=date A := by
    rw [b,l,date];omega
  have z : port A-↑(space (route A a))-675+↑(date A)=0 := by have := h.fit;omega
  have w : route A a=route A a++[] := (List.append_nil _).symm
  cases g : a.apply (Tap.value s) with
  | false =>
    rw [g] at c
    exact iff_of_false (h.reject p (.inl e.symm) c n) (fun y => Bool.noConfusion y.2)
  | true =>
    rw [g] at c
    have f := h.hit p ⟨[],w⟩ e z c
    have y := h.live p w e z
    have u := (Watch.clock p h.cold).2
    rw [e,h.fit] at u
    constructor
    · intro bad
      rcases Nat.lt_trichotomy n (date A) with l | rfl | l
      · exact False.elim (f.2 _ l bad)
      · exact ⟨rfl,rfl⟩
      rw [show n=date A+(n-date A) by omega,run_add] at bad
      exact False.elim (quiet y.1 (h.cap u) _ (by omega) bad)
    rintro ⟨rfl,_⟩
    exact f.1

theorem delayed (h : Ready x A a P) (p : Bridge.Arrival x (port A) P s t)
    (l : A+500+9≤t+mark s) (n : Nat) : ¬detector.fires (run x n) := by
  apply late h p _ n
  rw [(costs A a (Tap.value s)).2.1,date]
  omega

theorem test (h : Ready x A a P) (p : Bridge.Arrival x (port A) P s t)
    (c : Nat) (l : t+mark s=A+500+34*c) (n : Nat) :
    detector.fires (run x n) ↔ n=date A ∧ c=0 ∧ a.apply (Tap.value s)=true := by
  by_cases g : c=0
  · rw [instant h p (by omega) n,and_iff_right g]
  exact iff_of_false (delayed h p (by omega) n) (fun y => g y.2.1)

end Rule30.LampStop.Octave.Meter.Fine
