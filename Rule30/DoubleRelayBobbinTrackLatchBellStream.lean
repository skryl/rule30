import Rule30.DoubleRelayBobbinTrackLatchBellDecode
import Rule30.DoubleRelayBobbinTrackLatchBellRead

/-! Ignore all low samples and all command labels. The four successive
residues 4,3,3,4 certify a halt, and recur every four intervals after a
halt. The reader may start at any high it encounters. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P v : Word} {H : Prop} {i j k m : Nat} {r : Nat → Nat}

def dates (P v : Word) (launch : Bool) (r : Nat → Nat) (i : Nat) :=
  Clock.trace P v launch (r i)

def digit (f : Nat → Nat) (i : Nat) := (f (i+1)-f i)%7

def pattern (d : Nat → Nat) (i : Nat) :=
  d i=4 ∧ d (i+1)=3 ∧ d (i+2)=3 ∧ d (i+3)=4

theorem sound (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    {launch : Bool} (g : pattern (digit (dates P v launch r)) i) : H := by
  have a := e i
  have b := e (i+1)
  have c := e (i+2)
  have d := e (i+3)
  unfold pattern digit dates at g
  rw [value t h launch a,value t h launch b,value t h launch c,value t h launch d] at g
  rcases decode (legal h a) (legal h b) (legal h c) (legal h d)
    g.1 g.2.1 g.2.2.1 g.2.2.2 with ⟨u,y⟩|⟨u,y⟩
  · exact h.explicit.mp ⟨r i,a.1,u ▸ b.1,y ▸ c.1⟩
  · exact h.explicit.mp ⟨r (i+2),c.1,u ▸ d.1,y ▸ d.2.1⟩

theorem Honest.cover (e : Honest P v r) (u : Nat) (l : r 0≤u)
    (a : High (initial P v) u) : ∃i,r i=u := by
  have b (z : Nat) (h : r 0≤z) : ∃k,r k≤z ∧ z<r (k+1) := by
    induction z with
    | zero => have := (e 0).2.2.1;exact ⟨0,h,by omega⟩
    | succ z ih =>
      by_cases y : r 0≤z
      · obtain ⟨k,p,q⟩ := ih y
        by_cases x : z+1<r (k+1)
        · exact ⟨k,by omega,x⟩
        have := (e (k+1)).2.2.1
        exact ⟨k+1,by omega,by omega⟩
      have := (e 0).2.2.1
      exact ⟨0,h,by omega⟩
  obtain ⟨i,p,q⟩ := b u l
  exact ⟨i,Nat.le_antisymm p (Nat.le_of_not_gt fun g => (e i).2.2.2 u g q a)⟩

theorem Adj.unique {x : CTS.Config (table P)} (a : Adj x i j) (b : Adj x i k) : j=k := by
  exact Nat.le_antisymm (Nat.le_of_not_gt fun g => a.2.2.2 k b.2.2.1 g b.2.1)
    (Nat.le_of_not_gt fun g => b.2.2.2 j a.2.2.1 g a.2.1)

private theorem fire (u : iterateSource CTS.next (initial P v) j=seed P)
    (k : Nat) : High (initial P v) (j+k) ↔ k%40=0 ∨ k%40=10 ∨ k%40=20 ∨ k%40=34 := by
  rw [High,Code.plus,u,←high_iff P];rfl

private theorem block (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    (launch : Bool) (u : iterateSource CTS.next (initial P v) j=seed P) (z : r m=j) :
    r (m+4)=j+40 ∧ pattern (digit (dates P v launch r)) m := by
  have phase : j%8=0 := by rw [←Clock.phase h j,u];rfl
  have no (k : Nat) (a : j≤k) (b : k≤j+40)
      (c : k≠j) (d : k≠j+10) (f : k≠j+20) (g : k≠j+34) (y : k≠j+40) :
      ¬High (initial P v) k := by
    rw [show k=j+(k-j) by omega,fire u]
    omega
  have p : r (m+1)=j+10 :=
    (e m).unique ⟨(e m).1,(fire u 10).mpr (by decide),by omega,
      fun k a b => no k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have q : r (m+2)=j+20 :=
    (e (m+1)).unique ⟨(e _).1,(fire u 20).mpr (by decide),by omega,
      fun k a b => no k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have s : r (m+3)=j+34 :=
    (e (m+2)).unique ⟨(e _).1,(fire u 34).mpr (by decide),by omega,
      fun k a b => no k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have w : r (m+4)=j+40 :=
    (e (m+3)).unique ⟨(e _).1,(fire u 40).mpr (by decide),by omega,
      fun k a b => no k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  refine ⟨w,?_⟩
  unfold pattern digit dates
  rw [value t h launch (e m),value t h launch (e (m+1)),
    value t h launch (e (m+2)),value t h launch (e (m+3))]
  simp only [Nat.add_assoc,Nat.reduceAdd,z,p,q,s,w]
  rw [phase,show (j+10)%8=2 by omega,show (j+20)%8=4 by omega,show (j+34)%8=2 by omega,
    show j+10-j=10 by omega,show j+20-(j+10)=10 by omega,show j+34-(j+20)=14 by omega,
    show j+40-(j+34)=6 by omega]
  unfold tone weight
  decide +kernel

theorem cadence (t : Tuned P) (h : Emitter P v H) (e : Honest P v r) (launch : Bool) :
    (∃n,∀k,pattern (digit (dates P v launch r)) (n+k) ↔ k%4=0) ↔ H := by
  constructor
  · rintro ⟨n,g⟩
    exact sound t h e ((g 0).mpr rfl)
  intro x
  obtain ⟨j,b⟩ := h.stable x
  obtain ⟨n,z⟩ := e.cover (j+40*r 0) (by omega) ((fire (b (r 0)).1 0).mpr (by decide))
  have step (a : Nat) : r (n+4*a)=j+40*(r 0+a) := by
    induction a with
    | zero => exact z
    | succ a ih =>
      have y := (block t h e launch (b (r 0+a)).1 ih).1
      rw [Nat.mul_succ,Nat.add_assoc (r 0) a 1 |>.symm,Nat.mul_succ,←Nat.add_assoc,
        ←Nat.add_assoc]
      exact y
  have pat (a : Nat) := (block t h e launch (b (r 0+a)).1 (step a)).2
  refine ⟨n,fun k => ?_⟩
  generalize f : k/4=a
  have y := pat a
  have w := pat (a+1)
  unfold pattern at y w ⊢
  have d : k=4*a ∨ k=4*a+1 ∨ k=4*a+2 ∨ k=4*a+3 := by omega
  rcases d with d|d|d|d
  · rw [d];exact iff_of_true y (by omega)
  · rw [d,←Nat.add_assoc];omega
  · rw [d,←Nat.add_assoc];omega
  rw [d,←Nat.add_assoc]
  have := w.1
  rw [show n+4*(a+1)=n+4*a+3+1 by omega] at this
  omega

theorem detection (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    (launch : Bool) (n : Nat) :
    (∃i,n≤i ∧ pattern (digit (dates P v launch r)) i) ↔ H := by
  constructor
  · rintro ⟨i,_,p⟩
    exact sound t h e p
  intro x
  obtain ⟨j,a⟩ := (cadence t h e launch).mpr x
  exact ⟨j+4*n,by omega,(a _).mpr (Nat.mul_mod_right _ _)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
