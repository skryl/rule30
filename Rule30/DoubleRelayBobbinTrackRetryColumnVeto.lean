import Rule30.DoubleRelayBobbinTrackRetryColumnReader

/-! For every planned positive trial there is a one-site veto after
all earlier reads. It changes both executable classifiers to a live
zero, and never changes an earlier appointment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

variable (q : Panel) (p : Plan) (j t cutoff : Nat)

theorem header_first (data : List Bool) :
    Tally.roll data.length 1<release (Chime.device data) p j t cutoff := by
  apply Nat.lt_of_lt_of_le (Queue.timely _)
  apply Nat.le_trans _ (Nat.le_add_left _ t)
  exact Nat.le_mul_of_pos_right _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (late ..))

theorem later_veto :
    let l := index q p j cutoff+1
    cutoff<vetoTime q j t l := by
  intro l
  have u : cutoff<period q j*l := by
    have g := Nat.mod_lt cutoff (period_pos q j)
    have h := Nat.mod_add_div cutoff (period q j)
    have b : cutoff/period q j+1≤l := by unfold l index;omega
    exact Nat.lt_of_lt_of_le (by rw [Nat.mul_succ];omega) (Nat.mul_le_mul_left _ b)
  apply Nat.lt_of_lt_of_le u
  apply Nat.le_trans _ (Nat.le_add_left _ t)
  unfold period
  rw [Nat.mul_assoc q.P,Nat.mul_assoc q.P,Nat.mul_assoc (2^j)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem same_release :
    release q p j t cutoff=origin q j p.power (2*index q p j cutoff+1) t := by
  unfold release origin echo
  rw [Nat.pow_succ,Nat.mul_assoc (2^p.power),show 2*(index q p j cutoff+1)=
    2*index q p j cutoff+1+1 by omega]

def replay (x : Row) (l : Nat) :=
  let T := release q p j t cutoff
  let d := reach q (j+1)
  let a := wait q p j
  let c := port q (j+1)+↑T
  let e := port q (j+2)+↑T
  let y := run (changed q x j t l T) a
  if p.single then decode q d j y c (trigger y c (d-a))
  else recognize y c e (reach q (j+2)-a)

theorem changed_to_low {x : Row} (h : Ruler.frame x t=q.deck j [])
    (l : Nat) (z : l≤2*index q p j cutoff+1) : replay q p j t cutoff x l=some false := by
  let k := 2*index q p j cutoff+1
  let T := origin q j p.power k t
  let a := wait q p j
  let d := reach q (j+1)
  let c := port q (j+1)+↑T
  let e := port q (j+2)+↑T
  let y := run (changed q x j t l T) a
  let u := view (changed q x j t l T) T
  have w : q.touch u (j+2) := obstacle h l p.power k z
  have f : q.clear (j+1) u=true := by
    obtain ⟨b,v⟩ := (q.blank ..).mp w.1
    exact (q.blank ..).mpr ⟨b,fun i g r => v i (Int.lt_trans (q.decreasing (by omega)) g) r⟩
  have r : a≤d := Nat.min_le_right ..
  have m : d≤reach q (j+2) := by
    have : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
    unfold d reach;omega
  have first : First y c (d-a) :=
    (first_view ..).mp (armed q f r (Nat.le_refl _))
  have last : First y e (reach q (j+2)-a) :=
    (first_view ..).mp (armed q w.1 (Nat.le_trans r m) (Nat.le_refl _))
  rw [replay,same_release]
  change (if p.single then decode q d j y c (trigger y c (d-a))
    else recognize y c e (reach q (j+2)-a))=_
  split
  · have b : Listen q d j y c (some false) :=
      override q h p.power k l d a r (Nat.le_refl _) z
    obtain ⟨s,g,o⟩ := b
    rw [triggered first (Nat.le_refl _),first.unique g,o]
  have b : Observe y c e (some false) := pair_edited q h p.power k l a r z
  exact recognized b first (by omega) (fun _ => ⟨_,Nat.le_refl _,last⟩)

theorem causal {x : Row} (h : Ruler.frame x t=q.deck j []) :
    let l := index q p j cutoff+1
    cutoff<vetoTime q j t l ∧ vetoTime q j t l<release q p j t cutoff ∧
    run x (vetoTime q j t l) (vetoSite q j t l)=true ∧
    edit q x j t l (vetoSite q j t l)=false ∧
    issue q p j t cutoff x=none ∧ replay q p j t cutoff x l=some false := by
  intro l
  have b : l≤2*index q p j cutoff+1 := by unfold l;omega
  refine ⟨later_veto ..,?_,(generated h l).1,(generated h l).2,
    result q p j t cutoff h,changed_to_low q p j t cutoff h l b⟩
  rw [same_release]
  exact before q j t l _ _ b

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
