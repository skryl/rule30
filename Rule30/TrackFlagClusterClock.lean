import Rule30.TrackFlagClusterSlots

/-! The clock identifies the current epoch by iterated binary
lengths, a shift and saturation. The rank-zero branch avoids
forming the first large timestamp before the schedule starts. -/
namespace Rule30.TrackPairRead.Cluster
set_option Elab.async false
set_option maxHeartbeats 2200000

def clock (q m t : Nat) :=
  let k := group (rank q m t)
  k+min (k-1) ((t-start q m k)/stride q k)

variable {q m e t : Nat}

theorem bounds (q m t : Nat) :
    let k := group (rank q m t)
    k≤clock q m t ∧ clock q m t<2*k := by
  have h := groupPos (rank q m t)
  dsimp only [clock]
  refine ⟨Nat.le_add_right ..,?_⟩
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.min_le_left ..) _) (by omega)

theorem positive (q m t : Nat) : 0<clock q m t :=
  Nat.lt_of_lt_of_le (groupPos _) (bounds q m t).1

theorem located (q m t : Nat) : group (clock q m t)=group (rank q m t) :=
  fixed _ _ (bounds q m t).1 (bounds q m t).2

theorem dormant (g : rank q m t=0) : clock q m t=1 := by
  have a := bounds q m t
  dsimp only at a
  rw [g,group,Nat.log2_zero,Nat.pow_zero] at a
  omega

theorem begun (v : 0<q) (d : 0<rank q m t) : origin q m (clock q m t)≤t := by
  let k := group (rank q m t)
  have a : start q m k≤t := (reached m v (groupPos _)).mpr (floor d)
  have b : clock q m t-k≤(t-start q m k)/stride q k := by
    change k+min (k-1) ((t-start q m k)/stride q k)-k≤_
    rw [Nat.add_sub_cancel_left];exact Nat.min_le_right ..
  have y := Nat.mul_le_mul_left (stride q k) b
  have z : stride q k*((t-start q m k)/stride q k)≤t-start q m k :=
    Nat.mul_div_le _ _
  rw [origin,located]
  change start q m k+stride q k*(clock q m t-k)≤t
  omega

theorem early (v : 0<q) (d : rank q m t=0) : t<origin q m 1 := by
  have b : ¬start q m 1≤t := fun g => by have := (reached m v (by decide : 0<1)).mp g;omega
  rw [origin,show group 1=1 from Nat.le_antisymm (floor (by decide)) (groupPos 1)]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge b) (Nat.le_add_right ..)

theorem ends (v : 0<q) (m t : Nat) : t<origin q m (clock q m t+1) := by
  let k := group (rank q m t)
  let e := clock q m t
  have l : k≤e := (bounds q m t).1
  have h : e<2*k := (bounds q m t).2
  by_cases g : e+1<2*k
  · have a : group (e+1)=k := fixed _ _ (by exact Nat.le_succ_of_le l) g
    have y : (t-start q m k)/stride q k<e+1-k := by
      have s : e=k+min (k-1) ((t-start q m k)/stride q k) := rfl
      omega
    have b := (Nat.div_lt_iff_lt_mul (Nat.mul_pos v (Nat.two_pow_pos (48*k)))).mp y
    rw [Nat.mul_comm] at b
    change t-start q m k<stride q k*(e+1-k) at b
    change t<origin q m (e+1)
    rw [origin,a]
    omega
  have a : group (e+1)=2*k := by rw [show e+1=2*k by omega];exact double _
  have b : t<start q m (2*k) := Nat.lt_of_not_ge (fun d =>
    Nat.not_le.mpr (below _) ((reached m v (by have : 0<k := groupPos _;omega)).mp d))
  change t<origin q m (e+1)
  rw [origin,a]
  exact Nat.lt_of_lt_of_le b (Nat.le_add_right ..)

theorem unique (v : 0<q) (l : 0<e) (a : e=1 ∨ origin q m e≤t) (b : t<origin q m (e+1)) :
    clock q m t=e := by
  have y := ends v m t
  have h := positive q m t
  have x : e≤clock q m t := by
    by_cases d : clock q m t<e
    · have u := monotone v m (show 0<clock q m t+1 by omega) d
      omega
    omega
  by_cases d : e<clock q m t
  · have u := monotone v m (show 0<e+1 by omega) d
    by_cases g : rank q m t=0
    · have := dormant g;omega
    have r := begun v (Nat.pos_of_ne_zero g)
    omega
  omega

theorem current (v : 0<q) (l : 0<e) (a : origin q m e≤t) (b : t<origin q m (e+1)) :
    clock q m t=e := unique v l (.inr a) b

theorem tick (v : 0<q) (m t : Nat) :
    clock q m (t+1)=clock q m t ∨
      clock q m (t+1)=clock q m t+1 ∧ t+1=origin q m (clock q m t+1) := by
  let e := clock q m t
  have a : 0<e := positive q m t
  have b : t<origin q m (e+1) := ends v m t
  by_cases d : t+1=origin q m (e+1)
  · have h := step v m (show 0<e+1 by omega)
    have y : 0<stride q (group (e+1)) := Nat.mul_pos v (Nat.two_pow_pos _)
    exact .inr ⟨current (e:=e+1) v (by omega : 0<e+1) (Nat.le_of_eq d.symm) (by omega),d⟩
  have l : t+1<origin q m (e+1) := by omega
  left
  apply unique v a _ l
  by_cases g : rank q m t=0
  · exact .inl (dormant g)
  exact .inr (Nat.le_succ_of_le (begun v (Nat.pos_of_ne_zero g)))

end Rule30.TrackPairRead.Cluster
