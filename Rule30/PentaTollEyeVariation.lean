import Rule30.PentaTollEyeMid

/-! A finite obstruction for all short periods simultaneously
on each of the two raw high streams. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false
variable {Q : Type} {u : Station.Driver Q} {x : Row} {w : Nat → Bool}
variable {j n p : Nat}

def Flat {α : Type} (a : Nat → α) (j n p : Nat) :=
  ∀i,j≤i → i+p<j+n → a (i+p)=a i

theorem Flat.times {α : Type} {a : Nat → α} (h : Flat a j n p)
    (m : Nat) : Flat a j n (p*m) := by
  induction m with
  | zero => intro i _ _;simp
  | succ m ih =>
    intro i l b
    rw [Nat.mul_succ,←Nat.add_assoc] at b ⊢
    rw [h _ (by omega) b,ih i l (by omega)]

theorem sameSlice {α : Type} {f : Nat → α} {d : Nat}
    (h : ∀i,j≤i → i<j+n → f (i+d)=f i) :
    Pitch.slide f (j+d) n=Pitch.slide f j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Pitch.slide,Pitch.slide,h j (by omega) (by omega),
      show j+d+1=j+1+d by omega,ih (fun i l r => h i (by omega) (by omega))]

theorem variation (u : Station.Driver Q) {s : Two.Config Q}
    (r : record u.label w j n=Triad.beginAt s) (a : 0<p) (l : 2*(p*u.c.size)≤n) :
    ∃i,j≤i ∧ i+p<j+n ∧ w (i+p)≠w i := by
  apply Classical.byContradiction
  intro g
  have b : Flat w j n p := by
    intro i v m
    exact Decidable.byContradiction (fun h => g ⟨i,v,m,h⟩)
  have c : Flat u.label j n u.c.size := fun i _ _ => Pitch.phaseLetter _ _ _
  have t : tally u.label w j n=1 := by rw [tally,r,unique]
  refine noOne (d:=p*u.c.size) (Nat.mul_pos a (Nat.zero_lt_of_lt u.c.large)) ?_ l t
  intro m q
  have z : Pitch.slide (names u.label w) (j+p*u.c.size) m=
      Pitch.slide (names u.label w) j m := by
    apply sameSlice
    intro i v y
    rw [names,names,b.times _ _ v (by omega),Nat.mul_comm p,c.times _ _ v (by
      rw [Nat.mul_comm u.c.size];omega)]
  rw [tally,tally,record,record,z]

def Varies (w : Nat → Bool) :=
  ∀t b,∃j n,t≤j ∧ b≤n ∧ ∀p,0<p → p≤b → ∃i,j≤i ∧ i+p<j+n ∧ w (i+p)≠w i

theorem Ordered.varies (o : Ordered u x) (e : u.fits x) (g : Grows u) :
    Varies (u.contacts x) ∧ Varies (lamp x) := by
  constructor
  · intro t b
    obtain ⟨s,j,n,_,_,l,v,_,_,h,_⟩ := o.longRead e g (t+b+2*(b*u.c.size))
    refine ⟨j,n,by omega,by omega,fun p a r => variation u h a ?_⟩
    have := Nat.mul_le_mul_right u.c.size r
    omega
  intro t b
  obtain ⟨s,_,_,j,n,_,_,l,v,_,h⟩ := o.longRead e g (t+b+2*(b*u.c.size))
  refine ⟨j,n,by omega,by omega,fun p a r => variation u h a ?_⟩
  have := Nat.mul_le_mul_right u.c.size r
  omega

end Rule30.Penta.Toll.Eye
