import Rule30.TrackFlagRecallListen

/-! A single predetermined archive of at most quadratically many
samples in the clock bit length recovers all reports through t.
The finite observation windows are strictly separated. -/
namespace Rule30.TrackPairRead.Recall
open TrackFlag.Walk (epoch)
open TrackFlag.Glide (P)
open TrackFlag.Slate (enabled alive)
open TrackFlag.Walk.Feed (date)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {t u i j a b : Nat} {f g : Nat → Bool}

theorem separated (m : a<b) (l : i∈window p a) (h : j∈window p b) : i<j := by
  have y := (samples l).2
  have z := (samples h).1
  have d := Solo.room p a
  have q := Solo.room p (a+1)
  have r : date p (a+1)≤date p b := Fresh.later p m
  omega

def selected (p : CTS.Program) (e : Nat) :=
  if enabled (P p) e then window p e else []

def archive (p : CTS.Program) (t : Nat) :=
  ((List.range (epoch p t+1)).flatMap (selected p)).filter (·≤t)

theorem monotone (p : CTS.Program) (h : u≤t) : epoch p u≤epoch p t := by
  have a : u/P p≤t/P p := (Nat.le_div_iff_mul_le (TrackFlag.Glide.pos p)).mpr
    (Nat.le_trans (Nat.div_mul_le_self _ _) h)
  have y := Short.ascending a
  unfold epoch
  omega

theorem enabledAt (d : due p u) (l : base (epoch p u)≤j) (k : j≤epoch p u) :
    enabled (P p) j := by
  obtain ⟨c,m,_⟩ := location d.1
  have x := index (epoch p u)
  have s := (TrackFlag.Slate.stable c (i:=j-base (epoch p u)) (by omega)).1
  rwa [Nat.add_sub_of_le l] at s

theorem recorded (l : u≤t) (h : i∈visits p u) : i∈archive p t := by
  obtain ⟨d,j,v,y,b⟩ := found h
  have k := monotone p l
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩,
    decide_eq_true (Nat.le_trans (past h) l)⟩
  rwa [selected,if_pos (enabledAt d v y)]

theorem sufficient (h : ∀i,i∈archive p t → f i=g i) (l : u≤t) :
    query p f u=query p g u :=
  factors (fun i k => h i (recorded l k))

theorem total (p : CTS.Program) (t : Nat) :
    (archive p t).length≤(t.log2/16+1)*(3*t.log2/8+11) := by
  have m := Short.ascending (Nat.div_le_self t (P p))
  have k : epoch p t+1≤t.log2/16+1 := by unfold epoch;omega
  unfold archive
  apply Nat.le_trans (List.length_filter_le ..)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ k)
  apply Nat.le_trans (flat (b:=3*t.log2/8+11) (by
    intro j h
    rw [List.mem_range] at h
    rw [selected]
    split
    · rename_i d
      have a := alive d
      rw [size,Solo.span]
      unfold epoch at h
      omega
    exact Nat.zero_le _))
  rw [List.length_range]
  exact Nat.le_refl _

end Rule30.TrackPairRead.Recall
