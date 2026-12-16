import Rule30.DoubleRelayBobbinTrackSoloFencePairBoard

/-! A raw pair of successive lows at site 11 identifies exactly the positive generated transmissions, on every tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair
variable (s : Job)

theorem covered (t : Nat) (a : s.start≤t) :
    ∃n,(stage s n).beginAt≤t ∧ t<(stage s (n+1)).beginAt := by
  induction t with
  | zero =>
    have h : (stage s 0).beginAt=s.start := rfl
    have b := reach s 0
    exact ⟨0,by omega,by omega⟩
  | succ t ih =>
    by_cases m : s.start≤t
    · obtain ⟨n,g,h⟩ := ih m
      by_cases p : t+1<(stage s (n+1)).beginAt
      · exact ⟨n,by omega,p⟩
      have b := reach s (n+1)
      exact ⟨n+1,by omega,by omega⟩
    have h : (stage s 0).beginAt=s.start := rfl
    have b := reach s 0
    exact ⟨0,by omega,by omega⟩

/-- The observer tests the same two samples at every tick.
Stage numbers and appointments occur only in the specification. -/
theorem exact {t : Nat} (a : s.start≤t) :
    alarm (row s) t ↔ ∃n,t+1=receipt s n ∧ heads s.source s.payload (s.rank (index s n))=true := by
  constructor
  · obtain ⟨n,l,h⟩ := covered s t a
    exact fun e => ⟨n,(classified s n t l h).mp e⟩
  rintro ⟨n,l,h⟩
  have f := reach s n
  exact (classified s n t (by omega) (by omega)).mpr ⟨l,h⟩

theorem cofinal (H : Prop)
    (pos : (∃i,heads s.source s.payload (s.rank i)=true) ↔ H)
    (permanent : H → ∃k,∀i,k≤i → heads s.source s.payload (s.rank i)=true)
    (cut : Nat) : (∃t,s.start≤t ∧ cut≤t ∧ alarm (row s) t) ↔ H := by
  constructor
  · rintro ⟨t,g,_,h⟩
    obtain ⟨n,_,e⟩ := (Pair.exact s g).mp h
    exact pos.mp ⟨index s n,e⟩
  intro h
  obtain ⟨k,e⟩ := permanent h
  have g := bounds s (cut+k)
  refine ⟨receipt s (cut+k)-1,by omega,by omega,?_⟩
  exact (Pair.exact s (by omega)).mpr ⟨cut+k,by omega,e _ (by omega)⟩

theorem firstTwo : run (row s) s.start 11=true ∧ run (row s) (s.start+1) 11=true := by
  have m := (stage s 0).margin
  have b : (stage s 0).beginAt=s.start := rfl
  have y := (window s 0).plays (s.start+1) (by omega) (by omega)
  rw [b,show s.start+1-s.start=1 by omega] at y
  exact ⟨(window s 0).start,y⟩

theorem joined (t : Nat) (h : t<s.start) :
    alarm (row s) t ↔ t+1<s.start ∧ alarm s.east t := by
  by_cases b : t+1<s.start
  · rw [and_iff_right b,alarm,alarm,(preserved s).sample h,(preserved s).sample b]
  apply iff_of_false _ (by omega)
  rintro ⟨_,g⟩
  rw [show t+1=s.start by omega,(firstTwo s).1] at g
  contradiction

/-- Each possible detector outcome occurs at a known causal distance,
and none of the earlier samples is disturbed. -/
theorem earliest (n : Nat) (b : Bool) {j : Nat} (l : j<hops s n-1) :
    ¬alarm (Wire.set (run (row s) (tick s n)) (11+↑(hops s n)) b) j :=
  (window s n).earliest b l

theorem literal (n d : Nat) (l : (stage s n).depth<d) (r : d≤receipt s n) :
    let u := (stage s n).depth
    let k := hops s n
    (row s) (11-↑d)=Wire.control u k (Wire.pins u k (row s)) (11-↑d) :=
  (window s n).literal _ l r

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
