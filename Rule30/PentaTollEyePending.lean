import Rule30.PentaTollEyeShift

/-! Even a timing-free match forces every pickup after the
initial input to occur later than its paired emission.
At every generation boundary the undelivered suffix has
exactly the size and content of the next Triad generation. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false
variable {Q : Type} {u : Station.Driver Q} {x : Row}

theorem interval {α : Type} (a : Nat → α) (w : Nat → Bool) {j k : Nat} (e : j≤k) :
    (record a w 0 j).IsPrefix (record a w 0 k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [merge]
  exact ⟨_,rfl⟩

theorem Ordered.covers (o : Ordered u x) (e : u.fits x) (i : Nat) :
    ∃k j n,Round u x k j n ∧ j≤i ∧ i<j+n := by
  induction i with
  | zero =>
    obtain ⟨n,g⟩ := o.start
    exact ⟨0,0,n,g,Nat.le_refl _,by have := g.advances;omega⟩
  | succ i ih =>
    obtain ⟨k,j,n,a,b,c⟩ := ih
    by_cases l : i+1<j+n
    · exact ⟨k,j,n,a,by omega,l⟩
    obtain ⟨m,g⟩ := a.next e o
    exact ⟨_,_,_,g,by omega,by have := g.advances;omega⟩

theorem Ordered.available (o : Ordered u x) (e : u.fits x) (i : Nat) :
    (received u x 0 (i+1)).IsPrefix (Triad.beginAt u.s ++ sentOut u x 0 (u.D*i)) := by
  obtain ⟨k,j,n,a,b,c⟩ := o.covers e i
  have p : (received u x 0 (i+1)).IsPrefix (received u x 0 (j+n)) := interval _ _ c
  have r : (sentOut u x 0 (u.D*j)).IsPrefix (sentOut u x 0 (u.D*i)) :=
    interval _ _ (Nat.mul_le_mul_left _ b)
  have m := a.total
  unfold Matched at m
  rw [m] at p
  obtain ⟨w,d⟩ := r
  obtain ⟨v,f⟩ := p
  exact ⟨v++w,by rw [←List.append_assoc,f,List.append_assoc,d]⟩

theorem Round.pending {k j n : Nat} (a : Round u x k j n) (e : u.fits x) :
    Triad.beginAt u.s ++ sentOut u x 0 (u.D*(j+n))=
      received u x 0 (j+n) ++ (Triad.read u.p (phase u x j) (received u x j n)).out := by
  have b := a.total
  unfold Matched at b
  rw [b,(sweep u e j n).2.1,sentOut,Nat.mul_add,merge,Nat.zero_add,List.append_assoc]

end Rule30.Penta.Toll.Eye
