import Rule30.CompassBellApertureSevenSoundPortSpan

/-! Every sequence of arrays of bits has a limit on finite boxes
after restriction to an infinite subsequence. We only use agreement
on the requested box at arbitrarily large indices. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Diagonal

abbrev SetN := Nat → Prop
def Many (S : SetN) := ∀n,∃j≥n,S j
def Within (T S : SetN) := ∀j,T j → S j

variable {S T : SetN}

private theorem bit (h : Many S) (f : Nat → Bool) :
    ∃T,Many T ∧ Within T S ∧ ∀j k,T j → T k → f j=f k := by
  by_cases a : Many (fun j => S j ∧ f j=true)
  · exact ⟨_,a,fun _ y => y.1,fun _ _ y z => y.2.trans z.2.symm⟩
  unfold Many at a
  obtain ⟨n,u⟩ := Classical.not_forall.mp a
  refine ⟨fun j => S j ∧ f j=false,?_,fun _ y => y.1,fun _ _ y z => y.2.trans z.2.symm⟩
  intro m
  obtain ⟨j,l,e⟩ := h (n+m)
  exact ⟨j,by omega,e,Bool.eq_false_iff.mpr (fun q => u ⟨j,by omega,e,q⟩)⟩

private theorem line (h : Many S) (f : Nat → Nat → Bool) (a : Nat) :
    ∃T,Many T ∧ Within T S ∧ ∀j k,T j → T k → ∀i<a,f j i=f k i := by
  induction a with
  | zero => exact ⟨S,h,fun _ y => y,by intros;omega⟩
  | succ a ih =>
    obtain ⟨A,g,u,v⟩ := ih
    obtain ⟨B,l,q,r⟩ := bit g (fun j => f j a)
    refine ⟨B,l,fun j y => u j (q j y),?_⟩
    intro j k x y i e
    by_cases z : i<a
    · exact v _ _ (q j x) (q k y) i z
    rw [show i=a by omega];exact r _ _ x y

abbrev Frames := Nat → Nat → Nat → Bool
def Equal (f : Frames) (n : Nat) (T : SetN) :=
  ∀j k,T j → T k → ∀i<n,∀t<n,f j t i=f k t i

private theorem box (h : Many S) (f : Frames) (a b : Nat) :
    ∃T,Many T ∧ Within T S ∧ ∀j k,T j → T k → ∀i<a,∀t<b,f j t i=f k t i := by
  induction a with
  | zero => exact ⟨S,h,fun _ y => y,by intros;omega⟩
  | succ a ih =>
    obtain ⟨A,g,u,v⟩ := ih
    obtain ⟨B,l,q,r⟩ := line g (fun j t => f j t a) b
    refine ⟨B,l,fun j y => u j (q j y),?_⟩
    intro j k x y i e
    by_cases z : i<a
    · exact v _ _ (q j x) (q k y) i z
    rw [show i=a by omega];exact r _ _ x y

private noncomputable def nested (f : Frames) : Nat → {T : SetN // Many T}
  | 0 => ⟨fun _ => True,fun i => ⟨i,Nat.le_refl i,trivial⟩⟩
  | n+1 =>
    let h := box (nested f n).2 f (n+1) (n+1)
    ⟨Classical.choose h,(Classical.choose_spec h).1⟩

private theorem descend (f : Frames) (n : Nat) :
    Within (nested f (n+1)).1 (nested f n).1 ∧ Equal f (n+1) (nested f (n+1)).1 := by
  rw [nested]
  exact (Classical.choose_spec (box (nested f n).2 f (n+1) (n+1))).2

private theorem chain (f : Frames) {n m : Nat} (l : n≤m) :
    Within (nested f m).1 (nested f n).1 := by
  induction l with
  | refl => exact fun _ y => y
  | @step m _ ih => exact fun j y => ih _ ((descend f m).1 _ y)

private noncomputable def pick (f : Frames) (n : Nat) := Classical.choose ((nested f n).2 0)

noncomputable def limit (f : Frames) (t i : Nat) := f (pick f (max t i+1)) t i

theorem approximate (f : Frames) (n m : Nat) :
    ∃j≥m,∀t≤n,∀i≤n,limit f t i=f j t i := by
  obtain ⟨j,l,h⟩ := (nested f (n+1)).2 m
  refine ⟨j,l,?_⟩
  intro t p i q
  exact (descend f (max t i)).2 _ _ (Classical.choose_spec ((nested f (max t i+1)).2 0)).2
    (chain f (by omega) _ h) i (by omega) t (by omega)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Diagonal
