import Rule30.DoubleRelayBobbinTrackLocatorDistinct

/-! An executable finite-prefix estimator of the advance and recording offset. Uses just two fixed sites, with no candidate dates or ranks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

/-- Accept an age only when it is the only matching hypothesis at the
measured extent. A missing or ambiguous reading gives no answer. -/
def agrees (f g : Stream) (B : Nat) :=
  (List.range (B+1)).all fun i => f i==g i

def choices (x : Row) (f : Stream) (B : Nat) :=
  let y := Origin.measure f B
  (List.range (y/2+1)).filter fun a => agrees f (log x a (y-2*a)) B

def survey (x : Row) (f : Stream) (B : Nat) : Option (Nat × Nat) :=
  match choices x f B with
  | [a] => some (a,Origin.measure f B-2*a)
  | _ => none

variable {x : Row} {a b s t B : Nat} {f g : Stream}

theorem observed : agrees f g B=true ↔ Paired f g B := by
  simp [agrees,Paired,Nat.lt_succ_iff]

theorem candidate :
    a ∈ choices x f B ↔
    2*a≤Origin.measure f B ∧ Paired f (log x a (Origin.measure f B-2*a)) B := by
  simp only [choices,List.mem_filter,List.mem_range,observed]
  exact and_congr_left' (by omega)

theorem noCopies (x : Row) (f : Stream) (B : Nat) :
    (choices x f B).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem live (r : Clock.Root x) (l : extent a s≤B) :
    a ∈ choices x (log x a s) B := by
  rw [candidate,width r l,extent,Nat.add_sub_cancel_left]
  exact ⟨by omega,fun _ _ => rfl⟩

/-- Sound as soon as the westernmost one has been exposed by the
record. There is no clock bound on this implication. -/
theorem sound (r : Clock.Root x) (l : extent a s≤B)
    (z : survey x (log x a s) B=some (b,t)) :
    (b,t)=(a,s) := by
  have d := live r l
  rw [survey] at z
  split at z
  · next c u =>
      rw [u,List.mem_singleton] at d
      subst c
      rw [width r l,extent,Nat.add_sub_cancel_left] at z
      exact (Option.some.inj z).symm
  contradiction

theorem only (r : Clock.Root x) (l : budget (extent a s)≤B) :
    choices x (log x a s) B=[a] := by
  have u := Nat.le_trans (enough _) l
  have keep := live r u
  have unique (b : Nat) (m : b ∈ choices x (log x a s) B) : a=b := by
    rw [candidate,width r u] at m
    have e : extent b (extent a s-2*b)≤B := by
      have := m.1
      unfold extent at *
      omega
    exact (distinct r m.2 l e).1
  have d := noCopies x (log x a s) B
  cases h : choices x (log x a s) B with
  | nil => rw [h] at keep;contradiction
  | cons b bs =>
    have : a=b := unique b (by rw [h];simp)
    subst b
    cases bs with
    | nil => rfl
    | cons c cs =>
      have : a=c := unique c (by rw [h];simp)
      subst c
      simp [h] at d

theorem settled (r : Clock.Root x) (l : budget (extent a s)≤B) :
    survey x (log x a s) B=some (a,s) := by
  rw [survey,only r l,width r (Nat.le_trans (enough _) l),extent]
  simp [Nat.add_sub_cancel_left]

theorem bounded (x : Row) (e : Paired f g B) : survey x f B=survey x g B := by
  have d : choices x f B=choices x g B := by
    unfold choices
    rw [Origin.finite e]
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    rw [observed,observed]
    exact ⟨fun k i l => (e i l).symm.trans (k i l),
      fun k i l => (e i l).trans (k i l)⟩
  rw [survey,survey,d,Origin.finite e]

end Rule30.DoubleRelay.Bobbin.Track.Locator
