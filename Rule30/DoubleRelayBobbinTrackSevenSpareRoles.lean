import Rule30.DoubleRelayBobbinTrackSevenSpareBurst
import Rule30.DoubleRelayBobbinTrackSevenWheelRuns

/-! Arbitrary changes of positive run lengths preserve the two
ordered occurrences, even when a single service represents many
pulses and a single pulse has many services. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Wheel (Runs window Gridded receive)

variable {a b i j k l start lo hi : Nat} {p q y : Nat → Prop}
    {F : Nat → Nat → Prop} {x : Row} {H : Prop}

theorem inside (g : window a b p i j) : ∃u v,i≤u ∧ v≤j ∧ Match a b p u v := by
  suffices z : ∀n i j,j-i=n → window a b p i j → ∃u v,i≤u ∧ v≤j ∧ Match a b p u v
    from z _ i j rfl g
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro i j e ⟨x,v,w,y,s,h⟩
    by_cases r : ∃k,i<k ∧ k<j ∧ p k
    · obtain ⟨k,u,t,b'⟩ := r
      rcases h k u t b' with f|f
      · obtain ⟨c,d,m,l,r⟩ := ih (j-k) (by omega) k j rfl
          ⟨b',f,t,y,s,fun _ g => h _ (by omega)⟩
        exact ⟨c,d,by omega,l,r⟩
      obtain ⟨c,d,m,l,r⟩ := ih (k-i) (by omega) i k rfl
        ⟨x,v,u,b',f,fun _ g z => h _ g (by omega)⟩
      exact ⟨c,d,m,by omega,r⟩
    exact ⟨i,j,by omega,by omega,⟨x,w,y,fun t u b z => r ⟨t,u,b,z⟩⟩,v,s⟩

theorem Match.span (g : Runs a b p q F) (ne : a≠b)
    (m : Match a b p i j) (x : F i k) (y : F j l) :
    ∃u v,k≤u ∧ v≤l ∧ Match a b q u v := by
  have z := (g.agree x).2.2.1.mp m.2.1
  have w := (g.agree y).2.2.2.mp m.2.2
  have := g.order x y m.1.2.1
  refine inside ⟨(g.agree x).2.1,z,by omega,(g.agree y).2.1,w,?_⟩
  intro t u d h
  obtain ⟨n,f⟩ := g.only t h
  have p₁ := g.symm.order x f u
  have p₂ := g.symm.order f y d
  rcases Nat.eq_or_lt_of_le p₁ with e|e
  · exact .inl ((g.agree f).2.2.1.mp (e ▸ m.2.1))
  rcases Nat.eq_or_lt_of_le p₂ with s|s
  · exact .inr ((g.agree f).2.2.2.mp (s.symm ▸ m.2.2))
  exact False.elim (m.1.2.2.2 n e s (g.agree f).1)

theorem Twice.forward (g : Runs a b p q F) (ne : a≠b)
    (y : Twice a b p) : Twice a b q := by
  obtain ⟨i,j,k,l,m,n,t⟩ := y
  obtain ⟨c,u⟩ := g.total i m.1.1
  obtain ⟨d,v⟩ := g.total j m.1.2.2.1
  obtain ⟨e,w⟩ := g.total k n.1.1
  obtain ⟨f,z⟩ := g.total l n.1.2.2.1
  have := g.order v w (m.disjoint n ne t)
  obtain ⟨_,_,_,x,r⟩ := m.span g ne u v
  obtain ⟨_,_,s,_,h⟩ := n.span g ne w z
  exact ⟨_,_,_,_,r,h,Nat.lt_of_le_of_lt (by omega) h.1.2.1⟩

theorem roles (g : Runs a b p q F) (ne : a≠b) :
    Twice a b q ↔ Twice a b p := ⟨Twice.forward g.symm ne,Twice.forward g ne⟩

theorem restored (ne : a≠b) (safe : Wheel.pairHits a b p → H) (retry : H → Often a b p)
    (z : Burst a b p q start lo hi) (g : Armed (pair a b) x)
    (r : Runs a b q y F) (l : Gridded y) (e : Wheel.Supplies x y) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  obtain ⟨u,v,h⟩ := receive l e
  rw [detected g v,repeats g v,recognized ne,h,roles r ne,z.valid ne safe retry]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackChime.Seven.Spare
