import Rule30.RingChoiceCount

/-!
If 2^D settings have distinct pairs of length-D traces and D=12k,
one of the two traces has k fixed positions carrying arbitrary data.
All settings use the very same positions and the same lane.
-/
namespace Rule30.RingChoice
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem picked {α : Type} (m : Word) (l : List α) (h : l.length=m.length) :
    (pick m l).Sublist l ∧ (pick m l).length=pop m := by
  induction m generalizing l with
  | nil =>
    cases l
    · simp [pick,pop]
    contradiction
  | cons b m ih =>
    cases l with
    | nil => contradiction
    | cons a l =>
      obtain ⟨s,t⟩ := ih l (by simpa using h)
      cases b
      · exact ⟨s.cons a,by simp [pick,t,pop]⟩
      exact ⟨s.cons₂ a,by simp [pick,t,pop]⟩

theorem pick_map {α : Type} (m : Word) (l : List α) (f : α → Bool) :
    pick m (l.map f)=(pick m l).map f := by
  induction m generalizing l with
  | nil => cases l <;> rfl
  | cons b m ih =>
    cases l with
    | nil => cases b <;> rfl
    | cons a l => cases b <;> simp [pick,ih]

theorem pick_append (m n x y : Word) (h : m.length=x.length) :
    pick (m++n) (x++y)=pick m x++pick n y := by
  induction m generalizing x with
  | nil => cases x <;> first | rfl | contradiction
  | cons a m ih =>
    cases x with
    | nil => contradiction
    | cons b x => cases a <;> simp [pick,ih x (by simpa using h)]

def Free (f : Nat → Nat → Bool) (r : Nat) (ix : List Nat) : Prop :=
  ∀ w : Word,w.length=ix.length → ∃ i<r,ix.map (f i)=w

theorem Free.prefix {f : Nat → Nat → Bool} {r k : Nat} {ix : List Nat}
    (h : Free f r ix) (l : k≤ix.length) : Free f r (ix.take k) := by
  intro w e
  rw [List.length_take,Nat.min_eq_left l] at e
  obtain ⟨i,b,p⟩ := h (w++List.replicate (ix.length-k) false) (by simp;omega)
  refine ⟨i,b,?_⟩
  rw [List.map_take,p,←e,List.take_left]

def signature (d : Nat) (f g : Nat → Nat → Bool) (i : Nat) :=
  (List.range d).map (f i) ++ (List.range d).map (g i)

theorem choose {f g : Nat → Nat → Bool} {d r : Nat} (m : Word) (l : m.length=2*d)
    (p : Full (image (signature d f g) r) m) :
    ∃ u v : List Nat,u.Sublist (List.range d) ∧ v.Sublist (List.range d) ∧
      u.length+v.length=pop m ∧ Free f r u ∧ Free g r v := by
  let a := m.take d
  let b := m.drop d
  have s : a++b=m := List.take_append_drop d m
  have x : a.length=d := by simp [a,l];omega
  have y : b.length=d := by simp [b,l];omega
  obtain ⟨u,t⟩ := picked a (List.range d) (by simp [x])
  obtain ⟨v,z⟩ := picked b (List.range d) (by simp [y])
  have c : pop a+pop b=pop m := by rw [←s];simp only [pop,List.count_append]
  have bothFree (w q : Word) (hw : w.length=pop a) (hq : q.length=pop b) :
      ∃ i<r,(pick a (List.range d)).map (f i)=w ∧ (pick b (List.range d)).map (g i)=q := by
    obtain ⟨_,_,⟨i,h,rfl⟩,e⟩ := p (w++q) (by rw [List.length_append,hw,hq,c])
    rw [←s,signature,pick_append _ _ _ _ (by simp [x]),pick_map,pick_map] at e
    exact ⟨i,h,List.append_inj e (by simp [t,hw])⟩
  refine ⟨_,_,u,v,by rw [t,z,c],?_,?_⟩
  · intro w h
    obtain ⟨i,i',e,_⟩ := bothFree w (List.replicate (pop b) false) (h.trans t) (by simp)
    exact ⟨i,i',e⟩
  intro q h
  obtain ⟨i,i',_,e⟩ := bothFree (List.replicate (pop a) false) q (by simp) (h.trans z)
  exact ⟨i,i',e⟩

theorem lane {f g : Nat → Nat → Bool} (k : Nat) (pos : 0<k)
    (inj : ∀ i j, i<j → j<2^(12*k) → signature (12*k) f g i≠signature (12*k) f g j) :
    ∃ ix : List Nat,ix.Sublist (List.range (12*k)) ∧ ix.length=k ∧
      (Free f (2^(12*k)) ix ∨ Free g (2^(12*k)) ix) := by
  have e : 6*(2*k)=12*k := by omega
  have s : ∀ i<2^(6*(2*k)),(signature (12*k) f g i).length=12*(2*k) := by
    intro i _
    simp [signature]
    omega
  obtain ⟨m,l,t,p⟩ := independent (2*k) (by omega) s (by rw [e];exact inj)
  rw [e] at p
  obtain ⟨u,v,a,b,c,x,y⟩ := choose m (by omega) p
  by_cases h : k≤u.length
  · exact ⟨_,(List.take_sublist k u).trans a,by simp [Nat.min_eq_left h],Or.inl (x.prefix h)⟩
  have z : k≤v.length := by omega
  exact ⟨_,(List.take_sublist k v).trans b,by simp [Nat.min_eq_left z],Or.inr (y.prefix z)⟩

end Rule30.RingChoice
