import Rule30.CompassQueueMask

/-!
A progression of matching finite color blocks lets a family of
progressions with a common focus acquire a new color. All old
steps keep their low digits and gain the same high digits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask

structure Lift (Q k h w u B : Nat) (f : Paint) where
  a : Nat
  d : Nat
  positive : 0<d
  support : digits Q u d
  bounded : a+k*d≤B+Q^u
  copies : ∀ j<k, ∀ z≤w, f (Q^h*(a+j*d)+z)=f (Q^h*a+z)

theorem liftable {Q k h w u B r : Nat} {f : Paint}
    (p : 2≤Q) (e : 0<k) (b : colors r f) (x : progression Q k u B (vector Q h w r f)) :
    Nonempty (Lift Q k h w u B f) := by
  obtain ⟨a,d,m,v,g⟩ := x
  refine ⟨⟨a,d,m,v,?_,?_⟩⟩
  · have l := (g (k-1) (by omega)).1
    have z : a+k*d=a+(k-1)*d+d := by
      conv => lhs;rw [show k=k-1+1 by omega,Nat.succ_mul]
      omega
    have := v.less p
    omega
  intro j l z c
  exact same (f:=copy Q h f (a+j*d)) (g:=copy Q h f a) (fun _ => b _) (fun _ => b _)
    (g j l).2 z (by omega)

namespace Lift
variable {Q k h w u B : Nat} {f : Paint} (v : Lift Q k h w u B f)

def wide (_ : Lift Q k h w u B f) := Q^h*(B+Q^u)+w

theorem room (z : Nat) (c : z≤w) : Q^h*(v.a+k*v.d)+z≤v.wide :=
  Nat.add_le_add (Nat.mul_le_mul_left _ v.bounded) c

theorem completed (a : progression Q (k+1) h w (copy Q h f v.a)) :
    progression Q (k+1) (h+u) v.wide f := by
  obtain ⟨s,d,m,z,g⟩ := a
  refine ⟨Q^h*v.a+s,d,m,z.low u,?_⟩
  intro j l
  rw [Nat.add_assoc]
  have b := v.bounded
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : v.a≤B+Q^u)) (g j l).1,(g j l).2⟩

theorem move (s d j : Nat) :
    Q^h*v.a+s+j*(d+Q^h*v.d)=Q^h*(v.a+j*v.d)+(s+j*d) := by
  rw [Nat.mul_add j,Nat.mul_add (Q^h),←Nat.mul_assoc j (Q^h),Nat.mul_comm j (Q^h),
    Nat.mul_assoc (Q^h)]
  omega

theorem extend {n : Nat} (p : 2≤Q) (e : 0<k)
    (a : fan Q k n h w (copy Q h f v.a)) :
    progression Q (k+1) (h+u) v.wide f ∨ fan Q k (n+1) (h+u) v.wide f := by
  obtain ⟨y,c,l,distinct,g⟩ := a
  by_cases found : ∃ i<n, copy Q h f v.a y=c i
  · obtain ⟨i,b,d⟩ := found
    obtain ⟨s,j,m,z,u,r⟩ := g i b
    apply Or.inl
    apply v.completed
    refine ⟨s,j,m,z,?_⟩
    have start := r 0 e
    rw [Nat.zero_mul,Nat.add_zero] at start
    intro t a
    have bound : s+t*j≤y := u ▸ Nat.add_le_add_left (Nat.mul_le_mul_right j
      (Nat.le_of_lt_succ a)) s
    refine ⟨Nat.le_trans bound l,?_⟩
    rw [start]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with u'|u'
    · rw [u',u,d]
    exact r t u'
  let next : Paint := fun i => if i=n then copy Q h f v.a y else c i
  right
  refine ⟨Q^h*(v.a+k*v.d)+y,next,v.room y l,?_,?_⟩
  · intro i j a b
    dsimp only [next]
    rw [if_neg (by omega : i≠n)]
    split
    · exact fun d => found ⟨i,by omega,d.symm⟩
    exact distinct i j a (by omega)
  intro i b
  have pos : 0<Q^h*v.d := Nat.mul_pos (Nat.pow_pos (by omega)) v.positive
  dsimp only [next]
  by_cases eq : i=n
  · rw [if_pos eq]
    refine ⟨Q^h*v.a+y,Q^h*v.d,pos,v.support.high h,?_,?_⟩
    · simpa using v.move y 0 k
    intro j a
    have z := v.copies j a y l
    rw [show Q^h*v.a+y+j*(Q^h*v.d)=Q^h*(v.a+j*v.d)+y by simpa using v.move y 0 j]
    exact z
  rw [if_neg eq]
  obtain ⟨s,d,m,z,t,r⟩ := g i (by omega)
  refine ⟨Q^h*v.a+s,d+Q^h*v.d,by omega,z.sum v.support,by rw [v.move,t],?_⟩
  intro j a
  have bound : s+j*d≤y := t ▸ Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_of_lt a)) s
  rw [v.move,v.copies j a _ (Nat.le_trans bound l)]
  exact r j a

end Lift
end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
