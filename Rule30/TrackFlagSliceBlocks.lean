import Rule30.TrackFlagSliceSlots

/-! Start any group with an empty packet buffer. No delivered
rectangle can cross that group boundary. All true and false
comparisons within a full rectangle therefore agree with Solo. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag.Glide (P)
open TrackFlag.Slate
open Cluster (group)
set_option Elab.async false
set_option maxHeartbeats 2200000

def series (w : Word) (k : Nat) (f : Nat → Pipe p) (g : Nat → Bool) :=
  ∀j,k≤j → (f (j+1),g j)=send (P p) w j (f j)

variable {p : CTS.Program} {e a k i : Nat} {w : Word}
  {f : Nat → Pipe p} {g : Nat → Bool}

theorem channelAt (s : series w k f g) (b : block (P p) a) (l : k≤a)
    (y : ask a=body w) :
    channel (side a) (ticket a) (fun i => f (a+i)) (fun i => g (a+i)) := by
  intro i m
  obtain ⟨u,_,_,v,z,_⟩ := stable b (i:=i) m
  have d := s (a+i) (by omega)
  dsimp only
  rw [send,if_pos (show matchAt (P p) w (a+i) from ⟨u,v.trans y⟩),z] at d
  rw [←Nat.add_assoc,d]

theorem absent (s : series w k f g) (b : block (P p) a) (l : k≤a)
    (y : ask a≠body w) (u : i≤width a) : f (a+i)=f a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have d := s (a+i) (by omega)
    have m := stable b (i:=i) (by omega)
    have c : ¬matchAt (P p) w (a+i) := fun h => y (m.2.2.2.1.symm.trans h.2)
    rw [send,if_neg c,Prod.mk.injEq] at d
    rw [←Nat.add_assoc,d.1]
    exact ih (by omega)

theorem begins (u : enabled (P p) i) (l : group e≤i) : group e≤Recall.base i := by
  obtain ⟨b,h,z⟩ := Recall.location u
  have m := Recall.index i
  have y := inside (a:=Recall.base i) u (Nat.dvd_of_mod_eq_zero (by rw [z];exact b.2))
    (Nat.sub_le _ _) (by rw [z];omega)
  have v : e.log2≤i.log2 := (Nat.le_log2 (alive u)).mpr l
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : (2:Nat)>0) v) y.1

theorem prepared (s : series w (group e) f g) (u : f (group e)=ready (f (group e)).core)
    (l : group e≤i) (v : enabled (P p) i → i%width i=0) :
    f i=ready (f i).core := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases y : i=group e
    · rw [y];exact u
    cases i with
    | zero => omega
    | succ i =>
      have j : group e≤i := by omega
      by_cases d : enabled (P p) i
      · let a := Recall.base i
        obtain ⟨b,m,h⟩ := Recall.location d
        have low := begins d j
        have t := Recall.index i
        have z : i+1=a+width a := by
          by_cases c : i+1-a<width a
          · have r := stable b (i:=i+1-a) c
            rw [show a+(i+1-a)=i+1 by unfold a;omega] at r
            have := v r.1
            unfold a at *;omega
          unfold a at *;omega
        have r := ih a (by unfold a;omega) low (fun _ => b.2)
        rw [z]
        by_cases x : ask a=body w
        · exact aligned (channelAt s b low x) r (Nat.le_refl _)
        rw [absent s b low x (Nat.le_refl _)]
        exact r
      have x := s i j
      rw [send,if_neg (show ¬matchAt (P p) w i from fun h => d h.1),Prod.mk.injEq] at x
      rw [x.1]
      exact ih i (by omega) j (fun h => False.elim (d h))

theorem checked (s : series w (group e) f g) (u : f (group e)=ready (f (group e)).core)
    (h : matchAt (P p) w e) : g e=alarm p (P p) w e := by
  obtain ⟨b,l,_⟩ := Recall.location h.1
  have y := begins h.1 (Cluster.floor (Nat.pos_of_ne_zero (alive h.1)))
  have r := prepared s u y (fun _ => b.2)
  have a : ask (Recall.base e)=body w := (stable b l).2.2.2.1.symm.trans
    (by rw [Recall.index];exact h.2)
  have z := (received (channelAt s b y a) r (positive _) _ l).trans (event p b a l).symm
  rw [Recall.index] at z
  exact Bool.eq_iff_iff.mpr z

end Rule30.TrackPairRead.Slice
