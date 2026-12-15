import Rule30.CompassQueueMaskLift

/-!
Every finite coloring has an arbitrarily long monochromatic
progression with a nonzero binary-digit step. The available
digit positions are fixed before the coloring is supplied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask

def uniform (Q k : Nat) :=
  ∀ r, ∃ h w, ∀ f, colors r f → progression Q k h w f

theorem expand {Q k : Nat} (p : 2≤Q) (e : 0<k) (ih : uniform Q k) (r n : Nat) :
    ∃ h w, ∀ f, colors r f → progression Q (k+1) h w f ∨ fan Q k n h w f := by
  induction n with
  | zero =>
    exact ⟨0,0,fun _ _ => .inr ⟨0,fun _ => 0,Nat.le_refl _,by omega,by omega⟩⟩
  | succ n rec =>
    obtain ⟨h,w,a⟩ := rec
    obtain ⟨u,B,b⟩ := ih (r^(w+1))
    refine ⟨h+u,Q^h*(B+Q^u)+w,?_⟩
    intro f c
    obtain ⟨v⟩ := liftable p e c (b (vector Q h w r f) (coded c))
    rcases a (copy Q h f v.a) (fun _ => c _) with g|g
    · exact .inl (v.completed g)
    exact v.extend p e g

theorem exhausted {Q k r h w : Nat} {f : Paint}
    (e : 0<k) (b : colors r f) (a : fan Q k (r+1) h w f) : False := by
  obtain ⟨_,c,_,distinct,g⟩ := a
  have bound (i : Nat) : c (min i r)<r := by
    obtain ⟨x,d,_,_,_,y⟩ := g (min i r) (by omega)
    rw [←y 0 e]
    exact b _
  obtain ⟨i,j,d,l,z⟩ := Cascade.duplicate r (fun i => c (min i r)) bound
  rw [Nat.min_eq_left l,Nat.min_eq_left (by omega : i≤r)] at z
  exact distinct i j d (by omega) z

theorem line (Q k : Nat) (p : 2≤Q) : uniform Q (k+1) := by
  induction k with
  | zero =>
    intro r
    refine ⟨1,0,fun f _ => ⟨0,1,Nat.zero_lt_one,⟨[true],rfl,by simp [weight]⟩,?_⟩⟩
    intro j e
    simp [show j=0 by omega]
  | succ k ih =>
    intro r
    obtain ⟨h,w,g⟩ := expand p (Nat.succ_pos k) ih r (r+1)
    refine ⟨h,w,?_⟩
    intro f c
    rcases g f c with a|a
    · exact a
    exact False.elim (exhausted (Nat.succ_pos k) c a)

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
