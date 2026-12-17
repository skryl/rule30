import Rule30.TrackFlagRecallQuery

/-! A predetermined list of past samples sufficient to answer
any ordinary-tick query. The list is empty except at a possible
end of a block. It contains at most log₂ log₂ t short windows. -/
namespace Rule30.TrackPairRead.Recall
open TrackFlag.Slate (width allowance alive)
open TrackFlag.Glide (P)
open TrackFlag.Walk (epoch edge within)
open TrackFlag.Walk.Feed (date)
open Solo (span finish)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {t i j : Nat} {f g : Nat → Bool}

def visits (p : CTS.Program) (t : Nat) :=
  let e := epoch p t
  if due p t then (List.range (slot e+1)).flatMap (fun j => window p (base e+j))
  else []

theorem factors (h : ∀i,i∈visits p t → f i=g i) : query p f t=query p g t := by
  dsimp only [query]
  split
  · rename_i d
    apply localEmit
    intro j k
    apply localTrial
    intro i m
    apply h
    dsimp only [visits]
    rw [if_pos d]
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),m⟩
  rfl

theorem found (h : i∈visits p t) :
    due p t ∧ ∃j,base (epoch p t)≤j ∧ j≤epoch p t ∧ i∈window p j := by
  dsimp only [visits] at h
  split at h
  · rename_i d
    obtain ⟨k,l,b⟩ := List.mem_flatMap.mp h
    rw [List.mem_range] at l
    have y := index (epoch p t)
    exact ⟨d,_,Nat.le_add_right ..,by omega,b⟩
  contradiction

theorem duration (d : due p t) : 16*(epoch p t+1)≤t.log2 := by
  have u := alive d.1
  have a := Short.ascending (Nat.div_le_self t (P p))
  unfold epoch at *
  omega

theorem windows (d : due p t) : slot (epoch p t)+1≤t.log2.log2 := by
  have a := duration d
  rw [d.2.1]
  exact Nat.le_trans (allowance d.1) (Short.ascending (by omega))

theorem individual (d : due p t) (l : j≤epoch p t) :
    (window p j).length≤3*t.log2/8+11 := by
  have a := duration d
  rw [size,span]
  omega

theorem flat {l : List Nat} {v : Nat → List Nat} {b : Nat}
    (h : ∀j,j∈l → (v j).length≤b) : (l.flatMap v).length≤l.length*b := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have a := h y (by simp)
    have z := ih (fun i l => h i (List.mem_cons_of_mem _ l))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem budget (p : CTS.Program) (t : Nat) :
    (visits p t).length≤t.log2.log2*(3*t.log2/8+11) := by
  dsimp only [visits]
  split
  · rename_i d
    have y := windows d
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ y)
    apply Nat.le_trans (flat (b:=3*t.log2/8+11) (by
      intro j l
      rw [List.mem_range] at l
      have a := index (epoch p t)
      exact individual d (by omega)))
    rw [List.length_range];exact Nat.le_refl _
  exact Nat.zero_le _

theorem past (h : i∈visits p t) : i≤t := by
  obtain ⟨d,j,_,l,b⟩ := found h
  have y := (samples b).2
  have v := Fresh.later p l
  have a := d.2.2
  unfold finish span at a y
  omega

end Rule30.TrackPairRead.Recall
