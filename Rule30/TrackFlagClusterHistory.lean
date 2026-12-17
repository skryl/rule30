import Rule30.TrackFlagClusterQuery

/-! Every physical sample for an answer lies in its own group.
The complete required history is shorter than the prescribed
iterated binary logarithm of the query time. -/
namespace Rule30.TrackPairRead.Cluster
open TrackFlag.Glide (P pos)
open TrackFlag.Walk (epoch within)
set_option Elab.async false
set_option maxHeartbeats 1800000

def visits (p : CTS.Program) (m t : Nat) :=
  if active p m t then (Recall.visits p (localTime p m t)).map (liftTime p m) else []

variable {p : CTS.Program} {m i t : Nat} {f g : Nat → Bool}

theorem factors (h : ∀i,i∈visits p m t → f i=g i) : query p m f t=query p m g t := by
  rw [query,query]
  split
  · rename_i d
    apply Recall.factors
    intro i k
    apply h
    rw [visits,if_pos d]
    exact List.mem_map.mpr ⟨i,k,rfl⟩
  rfl

theorem band (p : CTS.Program) (m t : Nat) :
    let k := group (epoch p t)
    start (P p) m k≤liftTime p m t ∧ liftTime p m t<start (P p) m k+digits (P p) k := by
  have a := ((within p (epoch p t) t).mp rfl).2
  have b := enough p (epoch p t)
  have c := enclosed (P p) m (epoch p t)
  dsimp only [liftTime]
  exact ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),by omega⟩

theorem liftOrder (p : CTS.Program) (m : Nat) (g : 0<epoch p i) (l : i≤t) :
    liftTime p m i≤liftTime p m t :=
  Nat.add_le_add (monotone (pos p) m g (Recall.monotone p l)) l

theorem history (h : i∈visits p m t) :
    i≤t ∧ t<i+logs (m+1) t := by
  rw [visits] at h
  split at h
  · rename_i g
    obtain ⟨u,d,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,_,k⟩ := paired d
    have y := liftOrder p m a (Recall.past d)
    have l := (band p m u).1
    have b := band p m (localTime p m t)
    rw [k] at l
    rw [(back g).2] at y b
    have r := range (pos p) (groupPos _) m b.1
    exact ⟨y,by omega⟩
  contradiction

theorem sufficient {f g : Nat → Bool} (h : ∀i,t<i+logs (m+1) t → i≤t → f i=g i) :
    query p m f t=query p m g t :=
  factors (fun i l => h i (history l).2 (history l).1)

end Rule30.TrackPairRead.Cluster
