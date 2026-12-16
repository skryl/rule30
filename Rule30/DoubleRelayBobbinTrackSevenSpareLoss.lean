import Rule30.DoubleRelayBobbinTrackSevenSpareTrace

/-! Cold start and a single lost high. The nominated loss time need
not carry a high or be omitted. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Wheel (pairHits Link sent Supplies)

structure Once (p q : Nat → Prop) (start loss : Nat) : Prop where
  genuine : ∀t,q t → start≤t ∧ p t
  service : ∀t,start≤t → t≠loss → p t → q t

def Often (a b : Nat) (p : Nat → Prop) :=
  ∀bound,∃i j,bound≤i ∧ Match a b p i j

variable {a b start loss i j : Nat} {p q : Nat → Prop}
    {x : Row} {f : Nat → Nat} {H : Prop}

theorem Once.exclude (z : Once p q start loss) (h : ¬pairHits a b p)
    (m : Match a b q i j) : i<loss ∧ loss<j := by
  apply Classical.byContradiction
  intro e
  obtain ⟨⟨r,l,s,w⟩,u,v⟩ := m
  have t := z.genuine _ r
  apply h
  refine ⟨_,_,⟨t.2,l,(z.genuine _ s).2,?_⟩,u,v⟩
  exact fun k y d g => w k y d (z.service k (by omega) (by omega) g)

theorem Once.sound (z : Once p q start loss) (h : Twice a b q) : pairHits a b p := by
  apply Classical.byContradiction
  intro r
  obtain ⟨i,j,k,l,s,t,g⟩ := h
  have u := z.exclude r s
  have v := z.exclude r t
  exact t.1.2.2.2 j (by omega) g s.1.2.2.1

theorem Once.early (z : Once p q start loss) (m : Match a b p i j)
    (s : start≤i) (e : i≠loss) (d : j≠loss) : Match a b q i j := by
  obtain ⟨⟨r,l,u,w⟩,x,y⟩ := m
  exact ⟨⟨z.service _ s e r,l,z.service _ (by omega) d u,
    fun k g h b => w k g h (z.genuine _ b).2⟩,x,y⟩

theorem Once.often (z : Once p q start loss) (h : Often a b p) : Often a b q := by
  intro i
  obtain ⟨j,k,l,r⟩ := h (start+loss+i+1)
  have := r.1.2.1
  exact ⟨j,k,by omega,z.early r (by omega) (by omega) (by omega)⟩

theorem Often.twice (h : Often a b p) : Twice a b p := by
  obtain ⟨i,j,_,x⟩ := h 0
  obtain ⟨k,l,v,y⟩ := h (j+1)
  exact ⟨i,j,k,l,x,y,Nat.lt_trans v y.1.2.1⟩

theorem Once.valid (z : Once p q start loss) (safe : pairHits a b p → H)
    (retry : H → Often a b p) : Twice a b q ↔ H :=
  ⟨fun x => safe (z.sound x),fun x => (z.often (retry x)).twice⟩

theorem robust (d : a≠b) (safe : pairHits a b p → H) (retry : H → Often a b p)
    (z : Once p q start loss) (g : Armed (pair a b) x) (l : Link q f)
    (e : Supplies x (sent q f)) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have t := read d g l e dense
  rwa [z.valid safe retry] at t

end Rule30.TrackChime.Seven.Spare
