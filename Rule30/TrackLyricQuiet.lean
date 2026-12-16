import Rule30.TrackLyricGeometry

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)

theorem increasing {i j : Nat} (l : i≤j) : span i≤span j := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans (by omega : span i≤2^48*span j) (grow j)

theorem untouched {L : Lane} (v : Proper L) (r : Nat) : Band L (span r) := by
  intro t a b
  rw [Bool.eq_false_iff]
  intro e
  simp only [receive,List.any_eq_true,List.mem_range,issued] at e
  obtain ⟨i,_,s,h,d⟩ := e
  obtain ⟨u,w,_⟩ := inside v h
  rcases Nat.lt_or_ge i r with g|g
  · have n := increasing (show i+1≤r from g)
    have y := broad (i+1)
    unfold finish at w
    unfold blockTime at w y
    omega
  have := increasing g
  unfold start at u;omega

def Agree (L M : Lane) (t : Nat) :=
  ∀r c,c≤t → (L r=some c ↔ M r=some c)

theorem earlier {L M : Lane} {t : Nat} (a : Agree L M t)
    (i : Nat) (v : i≤t) : receive L i=receive M i := by
  apply Bool.eq_iff_iff.mpr
  simp only [receive,List.any_eq_true,List.mem_range,issued]
  apply exists_congr;intro r;apply and_congr_right;intro _
  apply exists_congr;intro c
  by_cases e : c+19=i
  · simp only [Event,a r c (by omega),e]
  simp [e]

theorem prefixRows {L M : Lane} {t : Nat} (a : Agree L M t)
    (x : Row) (i : Nat) (v : i≤t) : movie x L i=movie x M i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [movie,ih (by omega),earlier a i (by omega)]

theorem safeRead {L M : Lane} {s r : Nat} (a : Agree L M (s+3*blockTime))
    (x : Row) (E : Nat) (b : 3*span r≤s) :
    TrackDuet.read (camera x L) E (span r) s=TrackDuet.read (camera x M) E (span r) s := by
  apply TrackDuet.onTime b
  intro i e
  unfold camera
  rw [prefixRows a x i e]

end Rule30.TrackLyric
