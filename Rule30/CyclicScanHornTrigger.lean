import Rule30.CyclicScanHornEdit

/-! Both detectors retain their exact all-time interpretation across the single-site intervention, including every window crossing that instant. The changed pair appears again at the actual source head cells. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def vertical (x : Row) (j : Nat) (u : Bool) (t : Nat) :=
  ∀d,d<4096 → changed x j u (t+d) sensor=beat 0 d

variable {x y : Row} {p q j : Nat} {u : Bool}

theorem switch (g : Ready x p q u u) (l : 2≤j) (h : j<early p q) (t : Nat) :
    (vertical x j u t ↔ signal p q false true t) ∧
    (detector.fires (changed x j u t) ↔ signal p q false true t) := by
  have v := ready p q false true
  constructor
  · have e : vertical x j u t ↔ found (row p q false true) t := by
      unfold vertical found
      simp only [wave g v l h]
    exact e.trans (v.alarm _).1
  by_cases r : t<tick j
  · rw [changed,if_pos r,(g.alarm _).2]
    have qn (a b : Bool) : ¬signal p q a b t := by
      rintro ⟨k,d,w⟩
      have s := ((ended _ _ _ _ _).mp w).2
      have o := order p q b
      unfold tick at d r
      omega
    exact iff_of_false (qn _ _) (qn _ _)
  rw [changed,if_neg r,Seven.commonDetector (single g l h).2.2.2 (ordinary v l h),
    visit,←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt r)]
  exact (v.alarm _).2

theorem firstAfter (g : Ready x p q u u) (l : 2≤j) (h : j<early p q) :
    let t := tick (late p q)+952
    vertical x j u t ∧ detector.fires (changed x j u t) ∧
      ∀s,s<t → ¬vertical x j u s ∧ ¬detector.fires (changed x j u s) := by
  have d := ready p q false true
  have v := d.first
  have r : boundary p q true=late p q := rfl
  rw [r] at v
  dsimp only at v ⊢
  rw [(switch g l h _).1,(switch g l h _).2,←(d.alarm _).1]
  refine ⟨v.1,v.1,fun s w => ?_⟩
  rw [(switch g l h _).1,(switch g l h _).2,←(d.alarm _).1]
  exact ⟨(v.2.2 s w).1,(v.2.2 s w).1⟩

theorem feedback (g : Ready x p q u u) :
    let y := patch x 2 u
    dWord y=bits (D true) ∧ hWord y=bits (H false) ∧
    (∀i,i<p → rawHead (changed x 2 u (tick (2+i))) p q (2+i)=[false,false,true,false]) ∧
    rawHead (changed x 2 u (tick (first p q))) p q (first p q)=dWord y ∧
    rawHead (changed x 2 u (tick (second p q))) p q (second p q)=hWord y := by
  have h : 2<early p q := by have := dates p q;omega
  have v := ready p q false true
  have a := (single g (Nat.le_refl _) h).2.2.2
  have b := ordinary v (Nat.le_refl _) h
  have w (i : Nat) (l : 2≤i) :
      ∀r : Int, -7≤r → r≤7 → changed x 2 u (tick i) r=visit (row p q false true) i r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    have eq : tick (2+k)=tick 2+period*(4*k) := by unfold tick period;omega
    intro r c d
    rw [changed,visit,eq,if_neg (by omega),Nat.add_sub_cancel_left,run_add]
    have f := a.after (4*k)
    have t := b.after (4*k)
    by_cases j : r<0
    · exact (f.base _ j).trans (t.base _ j).symm
    have e : 8≤width (state (feed p q) (4*2) 0 (4*k)) := (by decide : ∀v,8≤width v) _
    have q := (f.word r.toNat (by omega)).symm.trans (t.word r.toNat (by omega))
    rw [show (0:Int)+↑r.toNat=r by omega] at q
    exact q
  have qh (i : Nat) (l : 2≤i) :
      rawHead (changed x 2 u (tick i)) p q i=rawHead (visit (row p q false true) i) p q i := by
    simp only [rawHead,dWord,hWord,w i l (-7) (by decide) (by decide),
      w i l (-6) (by decide) (by decide),w i l (-5) (by decide) (by decide),
      w i l (-4) (by decide) (by decide),w i l (-3) (by decide) (by decide),
      w i l 0 (by decide) (by decide),w i l 3 (by decide) (by decide),
      w i l 4 (by decide) (by decide),w i l 5 (by decide) (by decide),w i l 7 (by decide) (by decide)]
  have r (i : Int) (l : -7≤i) (m : i≤7) :
      patch x 2 u i=visit (row p q false true) 2 i := by
    simpa [changed,run] using w 2 (by decide) i l m
  have c := v.slots 2
  obtain ⟨_,k,f,s,_⟩ := c
  obtain ⟨z,e⟩ := v.retains (by decide) h
  have d : dWord (patch x 2 u)=bits (D true) := by
    rw [dWord,r _ (by decide) (by decide),r (-5) (by decide) (by decide),r 7 (by decide) (by decide),
      r (-4) (by decide) (by decide),k,f,e,s]
    rfl
  have n : hWord (patch x 2 u)=bits (H false) := by
    rw [hWord,r 5 (by decide) (by decide),r (-6) (by decide) (by decide),r (-5) (by decide) (by decide),
      r (-4) (by decide) (by decide),k,f,z,s]
    rfl
  refine ⟨d,n,fun i l => (qh _ (by omega)).trans (v.live i l).1,?_,?_⟩
  · rw [qh _ (by unfold first;omega),v.returned.1,v.appended.1,d]
  rw [qh _ (by unfold second first;omega),v.returned.2,v.appended.2,n]

end Rule30.CyclicScan.Horn
