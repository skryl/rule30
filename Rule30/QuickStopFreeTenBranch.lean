import Rule30.QuickStopFreeTenBounds

/-! Every modified orbit breaks. At a fast positive the
edit postpones the first loss, at every miss it induces
loss in 32 ticks. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Ten

variable {x : Row} {t k : Nat}

private theorem same {a b : Cover} (f : a.size=b.size) (g : a.data=b.data) (h : a.has x) :
    b.has x := by
  obtain ⟨n,d,r⟩ := a
  obtain ⟨m,e,t⟩ := b
  dsimp only at f g
  subst m
  subst e
  exact h

private theorem startCourse (a : Primed x) (g : quick x=true) :
    (course 0).has (change x) := by
  have u := loaded a
  rw [g] at u
  exact same (a:=layer true 0) (b:=course 0) (by decide +kernel) (by decide +kernel) u

private theorem test_eq {y : Row} {i : Fin (course t).size} (l : t≤88)
    (u : Upper y ((course t).width i.val) ((course t).get i.val)) :
    hit y=testAt t i.val := by
  rw [hit,gate u (valid ⟨t,by omega⟩ i).1,testAt]

private theorem walk (a : Primed x) (g : quick x=true) (m : k≤8)
    (h : ∀ j<k,trial (change x) j=false) (l : t≤11*k) :
    (course t).has (run (change x) t) := by
  induction t with
  | zero => exact startCourse a g
  | succ t ih =>
    obtain ⟨i,u⟩ := ih (by omega)
    obtain ⟨_,b,_,_,v⟩ := valid ⟨t,by omega⟩ i
    have y : t%11=0 → testAt t i.val=false := by
      intro e
      rw [←test_eq (i:=i) (by omega) u]
      have q := h (t/11) (by omega)
      rw [trial,show 11*(t/11)=t by omega] at q
      exact q
    obtain ⟨c,e⟩ := extend u b
    obtain ⟨f,p,r⟩ := v (show t<88 by omega) y c
    have w := clock ((active a).visit (k:=t/11) (fun j s => h j (by omega)))
      (h _ (by omega)) (t:=t%11) (by omega)
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at w
    have z := e.step
    rw [w] at z
    exact ⟨⟨_,f⟩,trim z p r⟩

private theorem endpoint (a : Primed x) (g : quick x=true) (m : k≤8)
    (h : ∀ j<k,trial (change x) j=false) :
    (trial (change x) k=true → k=4 ∨ k=6 ∨ k=8) ∧
    (k=8 → trial (change x) k=true) := by
  obtain ⟨i,u⟩ := walk a g m h (Nat.le_refl _)
  obtain ⟨_,_,f,b,_⟩ := valid ⟨11*k,by omega⟩ i
  rw [trial,test_eq (i:=i) (by omega) u]
  exact ⟨fun v => by have w := f (show 11*k%11=0 by omega) v;dsimp only at w;omega,
    fun p => b (by dsimp;omega)⟩

theorem bounded (a : Primed x) (g : quick x=true) :
    ∃ j,First (trial (change x)) j ∧ (j=4 ∨ j=6 ∨ j=8) := by
  have y : ∃ j,j≤8 ∧ trial (change x) j=true := by
    apply Classical.byContradiction
    intro e
    have f (j : Nat) (l : j<8) : trial (change x) j=false :=
      Bool.eq_false_iff.mpr (fun b => e ⟨j,by omega,b⟩)
    exact e ⟨8,Nat.le_refl _,(endpoint a g (Nat.le_refl _) f).2 rfl⟩
  obtain ⟨j,l,h⟩ := y
  obtain ⟨i,p⟩ := earliest (p:=trial (change x)) ⟨j,h⟩
  have m : i≤j := Nat.le_of_not_gt (fun v => Bool.false_ne_true ((p.2 j v).symm.trans h))
  exact ⟨i,p,(endpoint a g (by omega) p.2).1 p.1⟩

theorem sound (a : Primed x) (h : First (trial (change x)) k) :
    Loss (change x) (11*k+10) :=
  ⟨((active a).loss h).2.2,fun _ => (active a).word h,
    fun _ l => (active a).irreversible h l,(active a).exact_stop.1.mpr ⟨_,h.1⟩⟩

theorem fast (a : Primed x) (g : quick x=false) : Loss (change x) 32 := by
  have v := trials a
  have h : First (trial (change x)) 2 := ⟨by rw [v.2,g];rfl,v.1⟩
  exact sound a h

theorem late (a : Primed x) (g : quick x=true) :
    ∃ t,(t=54 ∨ t=76 ∨ t=98) ∧ Loss (change x) t := by
  obtain ⟨j,v,l⟩ := bounded a g
  exact ⟨_,by omega,sound a v⟩

end Rule30.Quick.Stop.Free.Port.Map.Ten
