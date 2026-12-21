import Rule30.GridRevisitMajorityHigherShiftStoreProfile

/-!
Every marked row converges through the third rail to a phase of
the checked profile. An ordinary cell synchronizes on a high western
neighbor. At a protected cell the comparison phase may advance by
the smaller period, preserving the entire matched prefix.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Chart
open Transit.Wake
open Carrier (ray Agree)
set_option maxHeartbeats 1200000
set_option Elab.async false

def Aligned (x : Row) (s j t : Nat) :=
  ∃d : Nat,Agree j (ray x t) (ray sample (s+t+4*d))

variable {x : Row} {s j t p : Nat}

theorem Aligned.after (h : Aligned x s j t) (q : Nat) : Aligned x s j (t+q) := by
  obtain ⟨d,l⟩ := h
  refine ⟨d,?_⟩
  rw [show s+(t+q)+4*d=s+t+4*d+q by omega,Carrier.add,Carrier.add sample]
  exact l.after q

theorem Aligned.branch (h : Aligned x s j t) (a : Rail sample p (↑j+1)) (dv : 4∣p) :
    Aligned x s (j+1) t := by
  obtain ⟨d,l⟩ := h
  by_cases eq : ray x t (↑j+1)=ray sample (s+t+4*d) (↑j+1)
  · refine ⟨d,fun k e=>?_⟩
    by_cases z : k=↑j+1
    · rwa [z]
    exact l _ (by omega)
  obtain ⟨u,du⟩ := dv
  refine ⟨d+u,fun k e=>?_⟩
  rw [show s+t+4*(d+u)=s+t+4*d+p by omega]
  by_cases z : k=↑j+1
  · rw [z,a.flip]
    exact (by decide : ∀b c : Bool,b≠c → b=(!c)) _ _ eq
  rw [a.before.repeat _ _ (by omega)]
  exact l _ (by omega)

private theorem lightAt (q : Nat) (lo : 0<j) (hi : j<214124)
    (a : j≠29) (b : j≠117) (c : j≠214123) :
    ∃r,r<16 ∧ ray sample (q+r) j=true := by
  obtain ⟨u,l,d⟩ := lights lo hi a b c
  let r := (u+16-q%16)%16
  refine ⟨r,by unfold r;omega,?_⟩
  rw [show q+r=u+16*((q+r)/16) by unfold r;omega,
    (thirdRail.before.multiple ((q+r)/16)).repeat u j (by omega)]
  exact d

theorem Aligned.next (h : Aligned x s j t) (lo : 0<j) (hi : j<214124)
    (a : j≠29) (b : j≠117) (c : j≠214123) :
    Aligned x s (j+1) (t+16) := by
  obtain ⟨d,l⟩ := h
  obtain ⟨r,e,q⟩ := lightAt (s+t+4*d) lo hi a b c
  have f := l.after r
  rw [←Carrier.add,←Carrier.add] at f
  have g : Aligned x s (j+1) (t+r+1) := by
    refine ⟨d,fun k u=>?_⟩
    rw [show s+(t+r+1)+4*d=s+t+4*d+r+1 by omega]
    by_cases z : k=↑j+1
    · rw [z,Carrier.advance,Carrier.advance,Int.add_sub_cancel,f _ (by omega),
        f _ (by omega),q]
      simp [localRule]
    rw [Carrier.add,Carrier.add sample]
    exact f.after 1 _ (by omega)
  rw [show t+16=t+r+1+(15-r) by omega]
  exact g.after _

theorem converge (h : Mark x s) (j : Nat) (l : j≤214124) : Aligned x s j (16*j) := by
  induction j with
  | zero =>
    refine ⟨0,?_⟩
    simp only [Nat.mul_zero,Nat.add_zero,start,Int.natCast_zero]
    intro k u
    exact (h.left _ u).trans (by simpa only [Nat.zero_add] using ((marked.after s).left _ u).symm)
  | succ j ih =>
    rw [Nat.mul_succ]
    have g := ih (by omega)
    by_cases z : j=0
    · subst j
      have f : Aligned x s 1 0 := by
        refine ⟨0,?_⟩
        simp only [Nat.mul_zero,Nat.add_zero,start,Int.natCast_one]
        have m := marked.after s
        rw [Nat.zero_add] at m
        intro k u
        by_cases d : k=1
        · rw [d]
          exact (by decide : ∀a b c : Bool,a≠b → c≠b → a=c) _ _ _ h.bit m.bit
        have q : k≤0 := by omega
        exact (h.left _ q).trans (m.left _ q).symm
      exact f.after 16
    by_cases a : j=29
    · subst j;exact (g.branch firstRail (by decide)).after _
    by_cases b : j=117
    · subst j;exact (g.branch secondRail (by decide)).after _
    by_cases c : j=214123
    · subst j;exact (g.branch thirdRail (by decide)).after _
    exact g.next (by omega) (by omega) a b c

theorem settled (h : Mark x s) (l : 16*214124≤t) : Aligned x s 214124 t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (converge h _ (Nat.le_refl _)).after a

theorem positions (h : Mark x s) :
    address x 0=30 ∧ address x 1=118 ∧ address x 2=214124 := by
  obtain ⟨d,e⟩ := converge h 214124 (Nat.le_refl _)
  exact ⟨(h.index ((firstRail.later _).load (fun k g=>e k (by omega)))).symm,
    (h.index ((secondRail.later _).load (fun k g=>e k (by omega)))).symm,
    (h.index ((thirdRail.later _).load (fun k g=>e k (by omega)))).symm⟩

theorem addresses : site 0=30 ∧ site 1=118 ∧ site 2=214124 := positions seed.mark

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Chart
