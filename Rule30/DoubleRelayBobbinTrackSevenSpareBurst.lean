import Rule30.DoubleRelayBobbinTrackSevenSpareLoss

/-! An arbitrary cold start and one finite damaged interval. Within
that interval the received signal can have any number of highs, so
long as a right endpoint never precedes a left endpoint. In particular
a complete blackout of unknown duration always qualifies. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Wheel (pairHits Link sent)

structure Burst (a b : Nat) (p q : Nat → Prop) (start lo hi : Nat) : Prop where
  cold : ∀t,q t → start≤t
  outside : ∀t,start≤t → (t<lo ∨ hi<t) → (q t ↔ p t)
  clean : ∀i j,lo≤i → i<j → j≤hi → q i → q j → i%7=b → j%7=a → False

variable {a b start lo hi i j : Nat} {p q : Nat → Prop}
    {x : Row} {f : Nat → Nat} {H : Prop}

theorem Match.disjoint {k l : Nat} (m : Match a b q i j) (n : Match a b q k l)
    (d : a≠b) (r : j<l) : j<k := by
  rcases Nat.lt_trichotomy k j with e|rfl|e
  · exact False.elim (n.1.2.2.2 _ e r m.1.2.2.1)
  · exact False.elim (d (n.2.1.symm.trans m.2.2))
  exact e

theorem Burst.cross (z : Burst a b p q start lo hi) (h : ¬pairHits a b p)
    (m : Match a b q i j) : lo≤j ∧ i≤hi := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨⟨r,l,s,w⟩,u,v⟩ := m
  have t := z.cold _ r
  apply h
  refine ⟨i,j,⟨(z.outside i t (by omega)).mp r,l,
    (z.outside j (by omega) (by omega)).mp s,?_⟩,u,v⟩
  exact fun k y d g => w k y d ((z.outside k (by omega) (by omega)).mpr g)

theorem Burst.sound (z : Burst a b p q start lo hi) (d : a≠b) (h : Twice a b q) :
    pairHits a b p := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,j,k,_,r,s,t⟩ := h
  exact z.clean j k (z.cross n r).1 (r.disjoint s d t) (z.cross n s).2
    r.1.2.2.1 s.1.1 r.2.2 s.2.1

theorem Burst.often (z : Burst a b p q start lo hi) (h : Often a b p) : Often a b q := by
  intro i
  obtain ⟨j,k,l,⟨r,d,t,e⟩,u,v⟩ := h (i+hi+start+1)
  refine ⟨j,k,by omega,⟨(z.outside j (by omega) (by omega)).mpr r,d,
    (z.outside k (by omega) (by omega)).mpr t,?_⟩,u,v⟩
  exact fun n y w g => e n y w ((z.outside n (by omega) (by omega)).mp g)

theorem Burst.valid (z : Burst a b p q start lo hi) (d : a≠b)
    (safe : pairHits a b p → H) (retry : H → Often a b p) : Twice a b q ↔ H :=
  ⟨fun h => safe (z.sound d h),fun h => (z.often (retry h)).twice⟩

theorem blackout (p : Nat → Prop) (a b start lo hi : Nat) :
    Burst a b p (fun t => start≤t ∧ (t<lo ∨ hi<t) ∧ p t) start lo hi := by
  refine ⟨fun _ h => h.1,fun _ u v => by simp only [u,v,true_and],?_⟩
  rintro i j u v w ⟨_,y,_⟩
  omega

theorem burst (d : a≠b) (safe : pairHits a b p → H) (retry : H → Often a b p)
    (z : Burst a b p q start lo hi) (g : Armed (pair a b) x) (l : Link q f)
    (e : Wheel.Supplies x (sent q f)) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have t := read d g l e dense
  rwa [z.valid d safe retry] at t

end Rule30.TrackChime.Seven.Spare
