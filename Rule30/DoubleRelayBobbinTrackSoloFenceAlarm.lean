import Rule30.DoubleRelayBobbinTrackSoloFenceBoard

/-! Three consecutive lows at the fixed site are necessary and sufficient for a positive physical report. Every intervening tick is classified. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Job
variable (s : Job)

theorem covered (t : Nat) (a : s.start≤t) :
    ∃n,(s.stage n).beginAt≤t ∧ t<(s.stage (n+1)).beginAt := by
  induction t with
  | zero =>
    have h : (s.stage 0).beginAt=s.start := rfl
    have b := s.reach 0
    exact ⟨0,by omega,by omega⟩
  | succ t ih =>
    by_cases m : s.start≤t
    · obtain ⟨n,g,h⟩ := ih m
      by_cases p : t+1<(s.stage (n+1)).beginAt
      · exact ⟨n,by omega,p⟩
      have b := s.reach (n+1)
      exact ⟨n+1,by omega,by omega⟩
    have h : (s.stage 0).beginAt=s.start := rfl
    have b := s.reach 0
    exact ⟨0,by omega,by omega⟩

/-- The observer tests the same three samples at every tick.
Stage numbers and appointments occur only in the specification. -/
theorem exact {t : Nat} (a : s.start≤t) :
    alarm s.row t ↔ ∃n,t+1=s.receipt n ∧ heads s.source s.payload (s.rank (s.index n))=true := by
  constructor
  · obtain ⟨n,l,h⟩ := s.covered t a
    exact fun e => ⟨n,(s.classified n t l h).mp e⟩
  rintro ⟨n,l,h⟩
  have f := s.reach n
  exact (s.classified n t (by omega) (by omega)).mpr ⟨l,h⟩

theorem cofinal (H : Prop)
    (pos : (∃i,heads s.source s.payload (s.rank i)=true) ↔ H)
    (permanent : H → ∃k,∀i,k≤i → heads s.source s.payload (s.rank i)=true)
    (cut : Nat) : (∃t,s.start≤t ∧ cut≤t ∧ alarm s.row t) ↔ H := by
  constructor
  · rintro ⟨t,g,_,h⟩
    obtain ⟨n,_,e⟩ := (s.exact g).mp h
    exact pos.mp ⟨s.index n,e⟩
  intro h
  obtain ⟨k,e⟩ := permanent h
  have g := s.bounds (cut+k)
  refine ⟨s.receipt (cut+k)-1,by omega,by omega,?_⟩
  exact (s.exact (by omega)).mpr ⟨cut+k,by omega,e _ (by omega)⟩

theorem firstTwo : run s.row s.start 11=true ∧ run s.row (s.start+1) 11=true := by
  have m := (s.stage 0).margin
  have b : (s.stage 0).beginAt=s.start := rfl
  have y := (s.window 0).plays (s.start+1) (by omega) (by omega)
  rw [b,show s.start+1-s.start=1 by omega] at y
  exact ⟨(s.window 0).start,y⟩

theorem joined (t : Nat) (h : t<s.start) :
    alarm s.row t ↔ t+2<s.start ∧ alarm s.east t := by
  by_cases b : t+2<s.start
  · rw [and_iff_right b,alarm,alarm,s.preserved.sample h,
      s.preserved.sample (show t+1<s.start by omega),s.preserved.sample b]
  apply iff_of_false _ (by omega)
  rintro ⟨_,_,g⟩
  rcases (show t+2=s.start ∨ t+2=s.start+1 by omega) with l|l
  · rw [l,s.firstTwo.1] at g;contradiction
  rw [l,s.firstTwo.2] at g;contradiction

end Job

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
