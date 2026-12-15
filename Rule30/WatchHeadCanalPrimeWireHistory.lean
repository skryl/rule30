import Rule30.WatchHeadCanalPrimeWireSwitch

/-! Splice a single pin change without resetting the receiver.
The period, first failure, and the four-cell alarm include all
earlier comparisons across both diagnostic interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
open Watched.Control.Seven.Edge
open Sound

def regular (n : Nat) (y : Nat → Row) := ∀t,face (y t)=beat (t+n)

structure Broken (n : Nat) (y : Nat → Row) (t : Nat) : Prop where
  delay : 13≤t
  before : ∀i<t,face (y i)=beat (i+n)
  expected : beat (t+n)=(false,false,true,true)
  actual : face (y t)=(false,false,true,false)

theorem normalSafe {n : Nat} {y : Nat → Row} (a : regular n y) (i : Nat) :
    ¬alarmBit.fires (y i) ∧ y (i+13) 0=y i 0 := by
  have e := a (i+13)
  rw [show i+13+n=i+n+13 by omega,Sound.period] at e
  exact ⟨fun p => ordinary _ ((a _).symm.trans ((alarmBit_iff _).mp p)),
    congrArg (fun z => z.2.2.2) (e.trans (a _).symm)⟩

theorem disrupted {n t : Nat} {y : Nat → Row} (h : Broken n y t) :
    alarmBit.fires (y t) ∧ y t 0≠y (t-13) 0 ∧
    (∀i<t,¬alarmBit.fires (y i)) ∧ (∀i,i+13<t → y (i+13) 0=y i 0) := by
  have g := h.delay
  refine ⟨(alarmBit_iff _).mpr h.actual,?_,?_,?_⟩
  · have u := h.before (t-13) (by omega)
    rw [←Sound.period,show t-13+n+13=t+n by omega,h.expected] at u
    have a : y (t-13) 0=true := congrArg (fun z => z.2.2.2) u
    have b : y t 0=false := congrArg (fun z => z.2.2.2) h.actual
    rw [a,b];decide
  · intro i l e
    exact ordinary _ ((h.before i l).symm.trans ((alarmBit_iff _).mp e))
  intro i l
  have e := h.before (i+13) l
  rw [show i+13+n=i+n+13 by omega,Sound.period] at e
  exact congrArg (fun z => z.2.2.2) (e.trans (h.before _ (by omega)).symm)

variable (n : Nat) (w : Chime.Input)

def forced (v : Bool) (i : Nat) :=
  if i<time n then Chime.history n w i else run (send n w v) (i-time n)

def arrival := time n+wait n w+1

theorem natural : forced n w (receive n w 6)=Chime.history n w := by
  funext i
  rw [forced,send,identity]
  split
  · rfl
  rename_i h
  rw [receive,Chime.history,Chime.splice,if_neg (by unfold time;omega),←run_add,
    Chime.splice,if_neg (by unfold time at *;omega),show time n-170+(i-time n)=i-170 by unfold time at *;omega]

private theorem shifted (i : Nat) (l : i≤time n) :
    Lower (Chime.history n w i) 0 (i+n) := by
  by_cases q : w=Chime.key
  · rw [q,Chime.ordinaryRoute]
    induction i with
    | zero =>
      simpa only [site,Int.sub_self] using Fork.westward (Chime.base n true) n
    | succ i ih =>
      rw [show i+1+n=i+n+1 by omega]
      exact (ih (by omega)).next (fun g => (Chime.first n).2 i
        (by unfold Chime.stamp;unfold time at l;omega) ((atZero _).mpr g))
  simpa only [site,Int.sub_self] using Fork.westward (stayed n w q i) n

private theorem start (v : Bool) : Lower (send n w v) 0 (time n+n) := by
  intro i
  rw [send,trial,if_neg (by omega),receive]
  exact shifted n w _ (by omega) i

private theorem safePrefix (v : Bool) (i : Nat)
    (l : ∀j<i,¬hit (run (send n w v) j) 0) :
    Lower (run (send n w v) i) 0 (time n+n+i) := by
  induction i with
  | zero => exact start n w v
  | succ i ih => exact (ih (fun j h => l j (by omega))).next (l _ (by omega))

theorem silent : regular n (forced n w true) := by
  intro i
  rw [forced]
  split
  · rename_i l
    exact Sound.normal (shifted n w _ (by omega))
  rename_i l
  have e := safePrefix n w true (i-time n) (fun j _ => by simpa using high n w 0 j)
  rw [show time n+n+(i-time n)=i+n by omega] at e
  exact Sound.normal e

theorem trigger : Broken n (forced n w false) (arrival n w) := by
  have v : (time n+n+wait n w)%13=11 := by
    unfold time wait delay
    split
    · split <;> omega
    omega
  refine ⟨by unfold arrival time;omega,?_,?_,?_⟩
  · intro i l
    rw [forced]
    split
    · exact Sound.normal (shifted n w _ (by omega))
    rename_i u
    have g := safePrefix n w false (i-time n) (fun j e =>
      (low n w).2 j (by unfold arrival at l;omega))
    rw [show time n+n+(i-time n)=i+n by omega] at g
    exact Sound.normal g
  · have z : (arrival n w+n)%13=12 := by unfold arrival;omega
    simp only [beat,ground,Canal.field,z]
    rfl
  rw [forced,if_neg (by unfold arrival;omega),
    show arrival n w-time n=wait n w+1 by unfold arrival;omega,run]
  exact disturbed (safePrefix n w false (wait n w) (low n w).2)
    ((atZero _).mpr (low n w).1) v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
