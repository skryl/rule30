import Rule30.TrackChimeFrostFlightBand

/-! An unbounded moving threshold detects a clock event when the
westbound flight reaches it. The predicate uses no arithmetic on
the date or the input. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def nextVisit (x : Row) (s a b : Nat) :=
  a<b ∧ flightTo x b s ∧ ∀u,a<u → u<b → ¬flightTo x u s

theorem uniqueVisit {x : Row} {s a b c : Nat} (p : nextVisit x s a b) (q : nextVisit x s a c) :
    b=c := Nat.le_antisymm
  (Nat.le_of_not_gt (fun l => p.2.2 _ q.1 l q.2.1))
  (Nat.le_of_not_gt (fun l => q.2.2 _ p.1 l p.2.1))

theorem stamp (w : Word) (n : Nat) :
    ∃r a,age w+n=2^r*a ∧ a%2=1 ∧ ∀s,
      (flightTo (seed w) n s ↔ s≤depth r) ∧ (breaks (seed w) n s ↔ s=depth r) := by
  obtain ⟨r,a,e,g⟩ := Sieve.valuation (age w+n) (by unfold age;omega)
  refine ⟨r,a,e,g,fun s => ?_⟩
  rw [seed,moveFlight,moveBreak,e]
  exact ⟨passage _ _ _ g,failureAt _ _ _ g⟩

theorem uniqueStop {w : Word} {n s u : Nat} (p : breaks (seed w) n s)
    (q : breaks (seed w) n u) : s=u := by
  obtain ⟨_,_,_,_,h⟩ := stamp w n
  exact ((h _).2.mp p).trans ((h _).2.mp q).symm

theorem through (w : Word) (n r : Nat) :
    flightTo (seed w) n (depth r) ↔ 2^r ∣ age w+n := by
  obtain ⟨j,a,e,g,f⟩ := stamp w n
  constructor
  · rw [seed,moveFlight]
    exact multiple _ _
  intro b
  by_cases l : r≤j
  · apply (f _).1.mpr
    by_cases h : r=j
    · rw [h];exact Nat.le_refl _
    exact Nat.le_of_lt (ordered _ _ (by omega))
  obtain ⟨k,t⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show j+1≤r by omega)) b
  rw [e,Nat.pow_succ,Nat.mul_assoc] at t
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) t
  omega

theorem beyond (w : Word) (n r : Nat) :
    flightTo (seed w) n (depth r+1) ↔ flightTo (seed w) n (depth (r+1)) := by
  obtain ⟨j,_,_,_,h⟩ := stamp w n
  rw [(h _).1,(h _).1]
  constructor
  · intro g
    by_cases l : j=r+1
    · rw [l];exact Nat.le_refl _
    by_cases t : r<j
    · exact Nat.le_of_lt (ordered _ _ (by omega))
    by_cases a : r=j
    · rw [a] at g;omega
    have := ordered j r (by omega)
    omega
  have := ordered r (r+1) (by omega)
  omega

theorem nextAt (w : Word) (r a : Nat) (h : flightTo (seed w) a (depth r)) :
    nextVisit (seed w) (depth r) a (a+2^r) := by
  have l := Nat.two_pow_pos r
  have b := (through _ _ _).mp h
  refine ⟨by omega,?_,?_⟩
  · rw [through,←Nat.add_assoc]
    exact Nat.dvd_add b (Nat.dvd_refl _)
  intro u e f g
  have v := (through _ _ _).mp g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt e)
  rw [←Nat.add_assoc] at v
  have t := Nat.dvd_sub v b
  rw [Nat.add_sub_cancel_left] at t
  have j := Nat.le_of_dvd (show 0<k by omega) t
  omega

end Rule30.TrackChime.Frost.Flight
