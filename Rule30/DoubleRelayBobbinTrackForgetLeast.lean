import Rule30.DoubleRelayBobbinTrackLocatorLate

/-! A sharper bound for unlabelled recordings. The only dependence on the unknown ordinary start is linear. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Forget
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Origin (core Stream)
open Locator (log Paired extent choices westSpan present Samples tape)
set_option Elab.async false

/-- Select the least compatible advance. Unlike the conservative
survey, this may give a provisional answer when several hypotheses
still match. The payoff is a uniform *additive* recording overhead
for every start on any one shot. -/
def least (x : Row) (f : Stream) (B : Nat) : Option (Nat × Nat) :=
  (choices x f B).head?.map fun a => (a,Origin.measure f B-2*a)

variable {x : Row} {f g : Stream} {B a s j : Nat}

theorem window (x : Row) (e : Paired f g B) : least x f B=least x g B := by
  have d : choices x f B=choices x g B := by
    unfold choices
    rw [Origin.finite e]
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    rw [Locator.observed,Locator.observed]
    exact ⟨fun k i l => (e i l).symm.trans (k i l),
      fun k i l => (e i l).trans (k i l)⟩
  rw [least,least,d,Origin.finite e]

theorem first (r : Clock.Root x) (l : extent a s≤B)
    (h : 2*Clock.bound a≤extent a s+B) :
    (choices x (log x a s) B).head?=some a := by
  have d := Locator.live r l
  have m : List.Pairwise (· ≤ ·) (choices x (log x a s) B) :=
    List.Pairwise.filter _ List.pairwise_le_range
  cases e : choices x (log x a s) B with
  | nil => rw [e] at d;contradiction
  | cons b ys =>
    have k : b ∈ choices x (log x a s) B := by rw [e];simp
    rw [e,List.mem_cons] at d
    rw [e,List.pairwise_cons] at m
    have z : b≤a := d.elim (fun q => by omega) (m.1 a)
    have u : a≤b := by
      apply Nat.le_of_not_gt
      intro c
      rw [Locator.candidate,Locator.width r l] at k
      have w : extent a s=extent b (extent a s-2*b) := by
        have := k.1
        unfold extent at *
        omega
      have t := Locator.exclusion r k.2 w c (j:=(B-extent a s)/2) (by omega)
      have q : Clock.bound (a-b)≤Clock.bound a := Nat.pow_le_pow_right (by decide)
        (show 2*(a-b)≤2*a by omega)
      omega
    simp [show a=b by omega]

theorem measured (r : Clock.Root x) (l : extent a s≤B)
    (h : 2*Clock.bound a≤extent a s+B) :
    least x (log x a s) B=some (a,s) := by
  rw [least,first r l h,Locator.width r l]
  simp [extent,Nat.add_sub_cancel_left]

theorem immediate (r : Clock.Root x) (l : Clock.bound a≤extent a s) :
    least x (log x a s) (extent a s)=some (a,s) :=
  measured r (Nat.le_refl _) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Forget
