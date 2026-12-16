import Rule30.DoubleRelayBobbinTrackQuietTight

/-! Every anti-periodic bit at distance sixteen can cover four of
the five coordinate pulses. The alternatives leave either the fourth
or the first coordinate for a different probe. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def Flip (f : Nat → Bool) (d : Nat) := ∀i,f (i+d) = !f i

private def Reject (a b c d e : Bool) := a≠b → a≠c → a=d ∧ a=e

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3000000 in
private theorem impossible : ∀ x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 : Bool,
    Reject false x3 x5 x9 true →
    Reject true true x6 x10 x3 →
    Reject x3 x5 x7 x11 true →
    Reject true x6 false x12 x5 →
    Reject x5 x7 x9 x13 x6 →
    Reject x6 false x10 x14 x7 →
    Reject x7 x9 x11 x15 false →
    Reject false x10 x12 (!false) x9 →
    Reject x9 x11 x13 (!false) x10 →
    Reject x10 x12 x14 (!true) x11 →
    Reject x11 x13 x15 (!x3) x12 →
    Reject x12 x14 (!false) (!true) x13 →
    Reject x13 x15 (!false) (!x5) x14 →
    Reject x14 (!false) (!true) (!x6) x15 →
    Reject x15 (!false) (!x3) (!x7) (!false) →
    False := by
  unfold Reject
  decide +kernel

private theorem yes {b : Bool} (h : b≠false) : b=true := by cases b <;> simp_all

theorem consecutive {f : Nat → Bool} {n : Nat} (h : Flip f (2*n)) :
    ∃i, i<6*n ∧ f i=false ∧ f (i+1)=true ∧ f (i+2)=true := by
  apply Classical.byContradiction
  intro z
  have r : ∃i,i<2*n ∧ f i≠f (i+1) := by
    apply Classical.byContradiction
    intro b
    have a (m : Nat) (l : m≤2*n) : f m=f 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have u : f m=f (m+1) := Classical.byContradiction (fun e => b ⟨m,l,e⟩)
        exact u.symm.trans (ih (by omega))
    have e := a _ (Nat.le_refl _)
    have d := h 0
    rw [Nat.zero_add,e] at d
    cases t : f 0 <;> rw [t] at d <;> contradiction
  obtain ⟨i,l,e⟩ := r
  have nxt (j : Nat) (u : j<4*n) (v : f j≠f (j+1)) : f (j+1) ≠ f (j+2) := by
    intro w
    cases b : f j with
    | false =>
      have p := yes (show f (j+1)≠false from b ▸ Ne.symm v)
      exact z ⟨j,by omega,b,p,w ▸ p⟩
    | true =>
      have p : f (j+1)=false := Bool.eq_false_iff.mpr (b ▸ Ne.symm v)
      refine z ⟨j+2*n,by omega,by simp [h j,b],?_,?_⟩
      · rw [show j+2*n+1=j+1+2*n by omega,h,p];rfl
      rw [show j+2*n+2=j+2+2*n by omega,h,←w,p];rfl
  have alt (m : Nat) (a : m≤2*n) : f (i+m)≠f (i+m+1) := by
    induction m with
    | zero => exact e
    | succ m ih => exact nxt (i+m) (by omega) (ih (by omega))
  have same (m : Nat) (a : m≤n) : f (i+2*m)=f i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have v := alt (2*m) (by omega)
      have u := alt (2*m+1) (by omega)
      rw [show i+(2*m+1)=i+2*m+1 by omega] at u
      rw [show i+2*(m+1)=i+2*m+1+1 by omega,Bool.eq_not_of_ne (Ne.symm u),
        Bool.eq_not_of_ne (Ne.symm v),Bool.not_not]
      exact ih (by omega)
  have q := same n (Nat.le_refl n)
  rw [h] at q
  cases b : f i <;> rw [b] at q <;> contradiction

private theorem conflict (g : Nat → Bool) (h : Flip g 16)
    (y0 : g 0=false) (y2 : g 2=true) (y4 : g 4=true)
    (a : ∀i,i<16 → Reject (g i) (g (i+2)) (g (i+4)) (g (i+8)) (g (i+1))) :
    False := by
  obtain ⟨v,w⟩ := a 0 (by decide) (by simp [y0,y2]) (by simp [y0,y4])
  have y8 : g 8=false := v.symm.trans y0
  have y1 : g 1=false := w.symm.trans y0
  have d0 : g 16= !g 0 := h 0
  have d1 : g 17= !g 1 := h 1
  have d2 : g 18= !g 2 := h 2
  have d3 : g 19= !g 3 := h 3
  have d4 : g 20= !g 4 := h 4
  have d5 : g 21= !g 5 := h 5
  have d6 : g 22= !g 6 := h 6
  have d7 : g 23= !g 7 := h 7
  apply impossible (g 3) (g 5) (g 6) (g 7) (g 9) (g 10) (g 11) (g 12) (g 13) (g 14) (g 15)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 1 (by decide)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 2 (by decide)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 3 (by decide)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 4 (by decide)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 5 (by decide)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 6 (by decide)
  · simpa only [Nat.reduceAdd,y0,y1,y2,y4,y8] using a 7 (by decide)
  · simpa only [Nat.reduceAdd,d0,y0,y1,y2,y4,y8] using a 8 (by decide)
  · simpa only [Nat.reduceAdd,d1,y0,y1,y2,y4,y8] using a 9 (by decide)
  · simpa only [Nat.reduceAdd,d2,y0,y1,y2,y4,y8] using a 10 (by decide)
  · simpa only [Nat.reduceAdd,d3,y0,y1,y2,y4,y8] using a 11 (by decide)
  · simpa only [Nat.reduceAdd,d0,d4,y0,y1,y2,y4,y8] using a 12 (by decide)
  · simpa only [Nat.reduceAdd,d1,d5,y0,y1,y2,y4,y8] using a 13 (by decide)
  · simpa only [Nat.reduceAdd,d0,d2,d6,y0,y1,y2,y4,y8] using a 14 (by decide)
  · simpa only [Nat.reduceAdd,d1,d3,d7,d0,y0,y1,y2,y4,y8] using a 15 (by decide)

theorem across {f : Nat → Bool} (h : Flip f 16) :
    ∃i, i<80 ∧ f i=false ∧ f (i+2)=true ∧ f (i+4)=true ∧
      (f (i+8)=true ∨ f (i+1)=true) := by
  obtain ⟨j,l,p,q,r⟩ := consecutive (n:=4) (f:=fun i => f (2*i))
    (fun i => by dsimp only;rw [Nat.mul_add,show 2*(2*4)=16 by decide,h])
  apply Classical.byContradiction
  intro z
  let g := fun i => f (2*j+i)
  apply conflict g (fun i => by dsimp [g];rw [←Nat.add_assoc,h]) p
    (by dsimp [g];rwa [Nat.mul_add] at q)
    (by dsimp [g];rwa [Nat.mul_add] at r)
  intro i li a b
  unfold g at *
  simp only [←Nat.add_assoc] at a b ⊢
  have c (m : Nat) (lm : m<64) (u : f m≠f (m+2)) (v : f m≠f (m+4)) :
      f m=f (m+8) ∧ f m=f (m+1) := by
    cases t : f m with
    | false =>
      rw [t] at u v
      have d : ¬(f (m+8)=true ∨ f (m+1)=true) :=
        fun e => z ⟨m,by omega,t,yes (Ne.symm u),
          yes (Ne.symm v),e⟩
      simp only [not_or,Bool.not_eq_true] at d
      exact ⟨d.1.symm,d.2.symm⟩
    | true =>
      rw [t] at u v
      have d : ¬(f (m+8)=false ∨ f (m+1)=false) := by
        intro e
        refine z ⟨m+16,by omega,by rw [h,t];rfl,?_,?_,?_⟩
        · rw [show m+16+2=m+2+16 by omega,h,Bool.eq_false_iff.mpr (Ne.symm u)];rfl
        · rw [show m+16+4=m+4+16 by omega,h,Bool.eq_false_iff.mpr (Ne.symm v)];rfl
        rw [show m+16+8=m+8+16 by omega,show m+16+1=m+1+16 by omega,h,h]
        simpa using e
      simp only [not_or,Bool.not_eq_false] at d
      exact ⟨d.1.symm,d.2.symm⟩
  exact c _ (by omega) a b

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
