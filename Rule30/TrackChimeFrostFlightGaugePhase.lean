import Rule30.TrackChimeFrostFlightGaugeLayer

/-! To copy a delay, remember which raw bits changed during
the reference interval. Wait for exactly the same set to change
relative to a new capture. No elapsed count is used. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Change (x : Row) (e : Int) (ds : List Nat) (a b s t : Nat) :=
  ∀d,d∈ds → (cell x e a d ^^ cell x e b d)=(cell x e s d ^^ cell x e t d)

def Wait (x : Row) (e : Int) (ds : List Nat) (a b s t : Nat) :=
  s≤t ∧ Change x e ds a b s t ∧ ∀u,s≤u → u<t → ¬Change x e ds a b s u

theorem shift (w : Word) (r s n : Nat) (h : 2^r ∣ s)
    (d : Nat) (p : d∈taps (r+1)) :
    (cell (Ribbon.row w) (Ribbon.edge w) s d ^^ cell (Ribbon.row w) (Ribbon.edge w) (s+n) d)=
    (cell (Ribbon.row w) (Ribbon.edge w) 0 d ^^ cell (Ribbon.row w) (Ribbon.edge w) n d) := by
  have u : ∃j,j≤r ∧ d=singleton.distance j := by
    clear h
    induction r with
    | zero => exact ⟨0,by omega,by simpa [taps] using p⟩
    | succ r ih =>
      rw [taps,List.mem_cons] at p
      rcases p with p|p
      · exact ⟨_,Nat.le_refl _,p⟩
      obtain ⟨j,l,f⟩ := ih p
      exact ⟨_,by omega,f⟩
  obtain ⟨j,l,rfl⟩ := u
  obtain ⟨k,rfl⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) h
  have g := stride w 0 j k
  rw [Nat.zero_add] at g
  rw [Nat.add_comm _ n,stride,g]
  exact (show ∀x y b : Bool, ((x ^^ b) ^^ (y ^^ b))=(x ^^ y) by decide) _ _ _

theorem copied (w : Word) (r s a n : Nat) (h : 2^r ∣ s) (g : 2^r ∣ a) :
    Change (Ribbon.row w) (Ribbon.edge w) (taps (r+1)) a (a+n) s (s+n) := by
  intro d p
  rw [shift w r a n g d p,shift w r s n h d p]

theorem arrives (w : Word) (r s a n t : Nat) (h : 2^r ∣ s) (g : 2^r ∣ a)
    (l : n<2^(r+1)) :
    Wait (Ribbon.row w) (Ribbon.edge w) (taps (r+1)) a (a+n) s t ↔ t=s+n := by
  have z := copied w r s a n h g
  have first : ∀u,s≤u → u<s+n → ¬Change (Ribbon.row w) (Ribbon.edge w) (taps (r+1)) a (a+n) s u := by
    intro u y m c
    obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt m)
    have v : Same (Ribbon.row w) (Ribbon.edge w) (taps (r+1)) u (s+n) := by
      intro d p
      have q := (z d p).symm.trans (c d p)
      exact (show ∀a b c : Bool, (a ^^ b)=(a ^^ c) → b=c by decide) _ _ _ q
    rw [f] at v
    have := Nat.le_of_dvd (show 0<j by omega) ((same ..).mp v)
    omega
  constructor
  · rintro ⟨p,q,v⟩
    by_cases f : t<s+n
    · exact (first _ p f q).elim
    by_cases m : s+n<t
    · exact (v _ (by omega) m z).elim
    omega
  rintro rfl;exact ⟨by omega,z,first⟩

end Rule30.TrackChime.Frost.Flight.Gauge
