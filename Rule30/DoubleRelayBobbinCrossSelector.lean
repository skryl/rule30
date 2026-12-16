import Rule30.DoubleRelayBobbinCrossBalance

/-! Every unequal pair changes the multiplier used on the entire
packed bank aperiodically. The separation time of two control tails
is given by a dyadic valuation of their normalized differences. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false
set_option maxHeartbeats 500000

def mode (s : State) (k : Nat) := (state free s k).p

theorem modeChange (s t : State) (d : Bool)
    (a : Whole s) (b : Ahead d s) (u : Whole t) (v : Ahead d t)
    (p : t.p=s.p) (z : Nat) (e : width d t=width d s+z) :
    (turn free t).p=(turn free s).p ↔ z%2=0 := by
  have x := (conserved s d a b).2.2
  have y := (conserved t d u v).2.2
  rw [p,e,Nat.mul_add] at y
  cases d <;> cases r : s.p <;> cases m : (turn free t).p <;>
    cases n : (turn free s).p <;> simp [offset,r,m,n,scale] at x y ⊢ <;> omega

theorem divergence (s t : State) (d : Bool)
    (a : Whole s) (b : Ahead d s) (u : Whole t) (v : Ahead d t)
    (p : t.p=s.p) (k r : Nat) (o : r%2=1)
    (e : width d t=width d s+2^k*r) :
    (∀i≤k,mode t i=mode s i) ∧ mode t (k+1)≠mode s (k+1) := by
  induction k generalizing s t r with
  | zero =>
    have l := modeChange s t d a b u v p _ e
    rw [Nat.pow_zero,Nat.one_mul] at l
    exact ⟨fun i h => by rw [show i=0 by omega];exact p,fun g => by have := l.mp g;omega⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc] at e
    have q := (modeChange s t d a b u v p _ e).mpr (by omega)
    have f := offsetChange s t d a b u v p q _ e
    rw [show 5*scale 3 s.p*(2*(2^k*r))=2*(2^k*(5*scale 3 s.p*r)) by ac_rfl] at f
    have w : (5*scale 3 s.p*r)%2=1 := by cases h : s.p <;> simp [scale] <;> omega
    obtain ⟨l,g⟩ := ih _ _ (whole s) (conserved s d a b).1
      (whole t) (conserved t d u v).1 q _ w (by omega)
    refine ⟨?_,g⟩
    intro i h
    cases i with
    | zero => exact p
    | succ i => exact l i (by omega)

theorem disjoint (s t : State) (d : Bool)
    (a : Whole s) (b : Ahead d s) (u : Whole t) (v : Ahead d t)
    (l : width d s<width d t) : ∃j,mode t j≠mode s j := by
  by_cases p : t.p=s.p
  · obtain ⟨k,r,e,o⟩ := difference (width d t) (width d s) (by omega)
    unfold Gap at e
    exact ⟨k+1,(divergence s t d a b u v p k r o (by omega)).2⟩
  exact ⟨0,p⟩

theorem autonomous (x y : Nat) (h : x≠y) (j p : Nat) (l : 0<p) :
    ∃k≥j,mode (pair x y) (k+p)≠mode (pair x y) k := by
  let s := pair x y
  let d := decide (y<x)
  have a : Whole s := by simp [Whole,right,s,pair,scale]
  have b : Ahead d s := by
    by_cases q : y<x <;> simp [Ahead,d,s,pair,right,scale,q] <;> omega
  obtain ⟨e,f,_⟩ := along s d a b j
  obtain ⟨u,v,t⟩ := along (state free s j) d e f p
  obtain ⟨r,g⟩ := disjoint _ _ d e f u v (by omega)
  refine ⟨j+r,by omega,?_⟩
  rw [show j+r+p=j+p+r by omega,mode,mode,advance _ _ (j+p) r,
    advance _ _ j p,advance _ _ j r]
  exact g

theorem bothModes (x y : Nat) (h : x≠y) (j : Nat) (b : Bool) :
    ∃k≥j,mode (pair x y) k=b := by
  obtain ⟨k,l,e⟩ := autonomous x y h j 1 (by decide)
  by_cases u : mode (pair x y) k=b
  · exact ⟨k,l,u⟩
  exact ⟨k+1,by omega,by cases b <;> cases z : mode (pair x y) k <;> simp_all⟩

end Rule30.DoubleRelay.Bobbin.Cross
