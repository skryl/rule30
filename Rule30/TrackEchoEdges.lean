import Rule30.TrackEchoComplete

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track hiding kind Kind
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

theorem ahead (h : u a=true) (l : a<b) (e : u b=true) :
    ∃j,j≤b ∧ next u a j := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases y : ∃i,a<i ∧ i<b ∧ u i=true
    · obtain ⟨i,g,r,s⟩ := y
      obtain ⟨j,v,z⟩ := ih i r g s
      exact ⟨j,by omega,z⟩
    refine ⟨b,by omega,h,l,e,?_⟩
    intro i g r
    cases m : u i with
    | false => rfl
    | true => exact False.elim (y ⟨i,g,r,m⟩)

theorem toward (h : top u p a) (e : low u p b) (l : a<b) (g : clear u p a b) :
    ∃i j,a≤i ∧ j≤b ∧ next u i j ∧ p i=26 ∧ p j=23 := by
  suffices f : ∀n a,b-a=n → top u p a → a<b → clear u p a b →
      ∃i j,a≤i ∧ j≤b ∧ next u i j ∧ p i=26 ∧ p j=23 from f _ _ rfl h l g
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x z t m v
    obtain ⟨j,w,s⟩ := ahead t.1 m e.1
    have f := s.2.1
    by_cases r : p j=23
    · exact ⟨x,j,by omega,w,s,t.2,r⟩
    have q : j<b := by
      by_cases y : j=b
      · subst j;exact False.elim (r e.2)
      omega
    have a := (v _ f q s.2.2.1).resolve_right r
    obtain ⟨i,k,y,d⟩ := ih (b-j) (by omega) j rfl ⟨s.2.2.1,a⟩ q
      (fun n o => v n (by omega))
    exact ⟨i,k,by omega,d⟩

theorem edges (z : matchWord u p) :
    ∃i j k,next u i j ∧ next u j k ∧ p i=26 ∧ p j=23 ∧
      (p k=26 ∨ p k=23 ∧ ∃l,next u k l ∧ (p l=23 ∨ p l=26)) := by
  obtain ⟨c,⟨a,b,g,r,h,e,v⟩,t⟩ := z
  obtain ⟨i,j,y,w,f,l,q⟩ := toward h e g (fun n s d => v n s (by omega))
  obtain ⟨k,m,z⟩ := ahead f.2.2.1 (show j<c by omega) t.1
  refine ⟨i,j,k,f,z,l,q,?_⟩
  have := f.2.1
  have := z.2.1
  rcases Nat.lt_or_eq_of_le m with u|rfl
  · rcases v k (by omega) u z.2.2.1 with s|s
    · exact .inl s
    obtain ⟨d,o,x⟩ := ahead z.2.2.1 u t.1
    refine .inr ⟨s,d,x,?_⟩
    have := x.2.1
    rcases Nat.lt_or_eq_of_le o with r|rfl
    · exact (v d (by omega) r x.2.2.1).symm
    exact .inr t.2
  exact .inl t.2

end Rule30.TrackEcho
