import Rule30.DoubleRelayBobbinTrackSevenWheelPair

/-! A two-phase listener can tolerate deletions of entire high windows inside any run of one role. All phases other than r,s have the same reset role. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {p q : Nat → Prop} {r s a b : Nat} {F : Nat → Nat → Prop}

/-- Endpoints with no intervening reset already guarantee a match. -/
def window (r s : Nat) (p : Nat → Prop) (a b : Nat) :=
  p a ∧ a%7=r ∧ a<b ∧ p b ∧ b%7=s ∧
    ∀i,a<i → i<b → p i → i%7=r ∨ i%7=s

theorem close (g : window r s p a b) : pairHits r s p := by
  suffices z : ∀n a b,b-a=n → window r s p a b → pairHits r s p from z _ a b rfl g
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro i j e ⟨x,v,l,y,w,h⟩
    by_cases a : ∃k,i<k ∧ k<j ∧ p k
    · obtain ⟨k,u,b,t⟩ := a
      rcases h k u b t with f|f
      · exact ih (j-k) (by omega) k j rfl
          ⟨t,f,b,y,w,fun _ g => h _ (by omega)⟩
      exact ih (k-i) (by omega) i k rfl
        ⟨x,v,u,t,f,fun _ g z => h _ g (by omega)⟩
    exact ⟨i,j,⟨x,l,y,fun t u b z => a ⟨t,u,b,z⟩⟩,v,w⟩

/-- A source pulse may stand for many received copies. Several source
pulses may also share a single representative. Both sides are covered
and the order is allowed to be weak. -/
structure Runs (r s : Nat) (p q : Nat → Prop) (F : Nat → Nat → Prop) : Prop where
  total : ∀i,p i → ∃j,F i j
  only : ∀j,q j → ∃i,F i j
  agree : ∀{a b},F a b → p a ∧ q b ∧ (a%7=r ↔ b%7=r) ∧ (a%7=s ↔ b%7=s)
  order : ∀{i j a b},F i a → F j b → i<j → a≤b

theorem Runs.symm (g : Runs r s p q F) : Runs r s q p (fun j i => F i j) where
  total := g.only
  only := g.total
  agree h := by
    obtain ⟨x,y,a,b⟩ := g.agree h
    exact ⟨y,x,a.symm,b.symm⟩
  order h k l := by
    apply Nat.le_of_not_gt
    intro e
    exact Nat.not_lt_of_ge (g.order k h e) l

theorem Runs.forward (g : Runs r s p q F) (ne : r≠s)
    (y : pairHits r s p) : pairHits r s q := by
  obtain ⟨i,j,⟨h,l,v,c⟩,z,w⟩ := y
  obtain ⟨a,x⟩ := g.total i h
  obtain ⟨b,m⟩ := g.total j v
  have xa := (g.agree x).2.2.1.mp z
  have xb := (g.agree m).2.2.2.mp w
  have := g.order x m l
  refine close (a:=a) (b:=b) ⟨(g.agree x).2.1,xa,by omega,(g.agree m).2.1,xb,?_⟩
  intro k u d t
  obtain ⟨n,f⟩ := g.only k t
  have p₁ := g.symm.order x f u
  have p₂ := g.symm.order f m d
  rcases Nat.eq_or_lt_of_le p₁ with e|e
  · exact .inl ((g.agree f).2.2.1.mp (e ▸ z))
  rcases Nat.eq_or_lt_of_le p₂ with k|k
  · exact .inr ((g.agree f).2.2.2.mp (k.symm ▸ w))
  exact False.elim (c n e k (g.agree f).1)

theorem Runs.exact (g : Runs r s p q F) (ne : r≠s) :
    pairHits r s q ↔ pairHits r s p := ⟨g.symm.forward ne,g.forward ne⟩

end Rule30.TrackChime.Seven.Wheel
