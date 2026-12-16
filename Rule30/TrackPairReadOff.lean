import Rule30.TrackPairReadScan

/-! Characterize the stop pair at *every* phase of the moving stream.
There is no command or launch precondition. -/
namespace Rule30.TrackPairRead
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem history (x y : Row) (r : Int) (n : Nat) :
    (pick x y r n=(false,false) ∧ ∀k,r-n≤k → k<r → x k=false ∧ y k=false) ∨
    ∃i,first r x y i (pick x y r n).1 (pick x y r n).2 := by
  induction n with
  | zero => exact .inl ⟨rfl,fun k l u => by omega⟩
  | succ n ih =>
    rcases ih with ⟨a,b⟩|⟨i,g⟩
    · simp only [pick,a,Bool.false_or,Bool.false_eq_true,if_false]
      by_cases e : x (r-n-1)=true ∨ y (r-n-1)=true
      · exact .inr ⟨_,by omega,e,rfl,rfl,fun k l u => b k (by omega) u⟩
      left
      have v : x (r-n-1)=false ∧ y (r-n-1)=false := by simpa using e
      refine ⟨by rw [v.1,v.2],?_⟩
      intro k l u
      by_cases f : k=r-n-1
      · rwa [f]
      exact b k (by omega) u
    · have a : ((pick x y r n).1 || (pick x y r n).2)=true :=
        Bool.or_eq_true _ _ |>.mpr g.2.1
      simp only [pick,a,if_true]
      exact .inr ⟨i,g⟩

theorem atStrobe (q : Panel) (t j n : Nat) (l : q.source-(n:Int)≤q.tap j) :
    pick (q.stream t) (q.stream (t+2^j)) q.source n=(true,false) ↔
    ∃m,t=2^j*(2*m+1) := by
  have c := q.cell t j
  have p := q.geometry j
  constructor
  · intro h
    rcases history (q.stream t) (q.stream (t+2^j)) q.source n with ⟨u,_⟩|⟨i,f⟩
    · rw [h] at u;contradiction
    rw [h] at f
    have a : i=q.tap j := by
      by_cases u : i<q.tap j
      · obtain ⟨x,y⟩ := f.2.2.2.2 _ u (by omega)
        exact False.elim (c.1 (y.trans x.symm))
      by_cases v : q.tap j<i
      · have k := c.2 _ v
        rw [f.2.2.1,f.2.2.2.1] at k
        contradiction
      omega
    subst i
    have s := ((q.blank _ _).mp ((q.reset t 0).mpr (by simp))).1
    have d := (q.reset t j).mp ((q.blank _ _).mpr
      ⟨s,fun k v w => (f.2.2.2.2 k v w).1⟩)
    obtain ⟨u,rfl⟩ := d
    have z : q.stream (2^j*u) (q.tap j)=true := f.2.2.1
    rw [q.active,decide_eq_true_eq] at z
    exact ⟨u/2,congrArg (2^j*·) (by omega)⟩
  · rintro ⟨m,e⟩
    have g : q.touch (q.stream t) j := by rw [e];exact q.tagged _ _
    have d := ((q.blank _ _).mp g.1).2
    apply latch _ l
    refine ⟨by omega,.inl rfl,g.2,?_,?_⟩
    · cases v : q.stream (t+2^j) (q.tap j) with
      | false => rfl
      | true => exact False.elim (c.1 (v.trans g.2.symm))
    intro k v w
    exact ⟨d k v w,(c.2 k v).trans (d k v w)⟩

theorem arbitrary (q : Panel) (j s : Nat) :
    observe q (q.stream s) j=(true,false) ↔ ∃m,s=2^j*(8*m+1) := by
  have e : s+2^j*7=s+2^j*3+2^(j+2) := by rw [Nat.pow_add];omega
  rw [observe,a,b,q.clock,q.clock,e,atStrobe _ _ _ _ (far q j 2 (by decide))]
  apply exists_congr
  intro m
  rw [Nat.pow_add,Nat.mul_assoc,show 2^2=4 from rfl,
    show 4*(2*m+1)=8*m+1+3 by omega,Nat.mul_add (2^j) (8*m+1) 3]
  omega

end Rule30.TrackPairRead
