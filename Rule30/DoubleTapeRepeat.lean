import Rule30.DoubleTapeSwitch

/-! A periodic right tail restores the full control region on a
dyadic multiple of its period. Both countdowns and the controlled
write recur while the spatial A marker grows without bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

def Returns (x : Row) (j : Int) (t : Nat) := ∀ r≥j, frame x t r=x r

variable {x : Row} {j : Int} {t : Nat}

theorem Returns.twice (h : Returns x j t) : Returns x (j-1) (t+t) := by
  intro k hk
  rw [add]
  by_cases hi : j≤k
  · exact (Ruler.same h t k hi).trans (h _ hi)
  by_cases a : frame x t k=x k
  · have e (i : Int) (l : k≤i) : frame x t i=x i := by
      by_cases eq : i=k
      · rwa [eq]
      exact h _ (by omega)
    exact (Ruler.same e t k (by omega)).trans a
  have r : Rightmost (frame x t) x k := ⟨a,fun i l => h i (by omega)⟩
  exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ (Ruler.front r t).1 a

theorem Returns.deep (h : Returns x j t) (d : Nat) :
    Returns x (j-d) (t*2^d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,
      show j-↑(d+1:Nat)=j-d-1 by omega]
    exact ih.twice

theorem Returns.repeatAt (h : Returns x j t) (m u : Nat) :
    ∀ r≥j, frame x (t*m+u) r=frame x u r := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro r hr
    rw [Nat.mul_succ,Nat.add_comm (t*m),Nat.add_assoc,add x t]
    exact (Ruler.same h _ _ hr).trans (ih r hr)

theorem stockReturn (h : ∀ r≥j, x r=stock 0 r) : Returns x j 2020 := by
  intro r hr
  rw [Ruler.same h _ _ hr,h _ hr,phase,stock,stock]
  exact bit.same (by omega)

def depth (w n b : Nat) :=
  (rightCell (dock w) b+1-(lower w n-5)).toNat

def period (w n b : Nat) := 2020*2^depth w n b

theorem restored (w a n b c : Nat) (p s d : Bool) :
    Returns (triple w a n b c p s d) (lower w n-5) (period w n b) := by
  have pos : (0:Int)≤↑(2^n:Nat) := Int.ofNat_nonneg _
  have high (j : Int) (hj : rightCell (dock w) b+1≤j) :
      triple w a n b c p s d j=stock 0 j := by
    have l : lower w n≤j := by unfold lower leftCell;unfold rightCell dock at hj;omega
    have e : dock w≤j := by unfold rightCell at hj;omega
    simp only [triple,stack,if_neg (by omega : ¬j<lower w n-5),if_neg (by omega : ¬j<lower w n)]
    change (if j<dock w then _ else accumulator w w b p s j)=_
    rw [if_neg (by omega)]
    simp only [accumulator,loaded,board,clear,armed,
      if_neg (by omega : j≠dock w-5),if_neg (by omega : j≠dock w-4),
      if_neg (by omega : j≠dock w-3),if_neg (by omega : j≠dock w-2),
      if_neg (by omega : j≠dock w-1),if_neg (by omega : j≠rightCell (dock w) b),
      if_neg (by unfold leftCell;unfold dock at e;omega : j≠leftCell w)]
  have g := (stockReturn high).deep (depth w n b)
  rw [show rightCell (dock w) b+1-↑(depth w n b)=lower w n-5 by
    unfold depth lower leftCell rightCell dock;omega] at g
  exact g

/-- Every intervening tick of the entire upper region repeats, not
only the gate times. The A marker has meanwhile advanced again. -/
theorem recurring (w a n b c : Nat) (p s d : Bool)
    (room : a+9*2^n+9≤w) (lt : c<2^n) (m : Nat) :
    let x := triple w a n b c p s d
    let t := period w n b*m
    let q := 2^depth w n b*m
    Registers (run x t) (dock w+t) (a+q) b ∧
    Registers (run x t) (lower w n+t) (a+q) c ∧
    Store (run x t) (lower w n+t) false d ∧
    ∀ u : Nat, ∀ j≥lower w n-5, frame x (t+u) j=frame x u j := by
  let x := triple w a n b c p s d
  let t := period w n b*m
  let q := 2^depth w n b*m
  have e := (restored w a n b c p s d).repeatAt m
  have f (j : Int) (hj : lower w n-5≤j) : run x t (j+t)=x j := by
    have h := e 0 j hj
    rw [Nat.add_zero,Ruler.origin] at h
    exact h
  obtain ⟨u,v,r⟩ := triple.start w a n b c p s d room lt
  have h : Bank (run x t) (a+q) := by
    unfold t period
    rw [Nat.mul_assoc]
    exact u.left.grow q
  have g (o : Int) (lo : lower w n≤o) (k : Nat) (a : Incoming x o k) :
      Incoming (run x t) (o+t) k := by
    obtain ⟨y,edge,witness⟩ := a
    refine ⟨y,⟨?_,?_⟩,witness⟩
    · rw [shift,←Int.add_assoc,f _ (by omega)]
      exact edge.1
    intro j hj
    rw [shift,←Int.add_assoc,f _ (by omega)]
    exact edge.2 _ hj
  have low : lower w n≤dock w := by unfold lower leftCell dock;omega
  have apart := v.apart
  have eq : t=2020*q := by unfold t period q;rw [Nat.mul_assoc]
  refine ⟨⟨h,g _ low _ u.right,by omega⟩,⟨h,g _ (by omega) _ v.right,by omega⟩,?_,e⟩
  have same (i : Int) (hi : i≤5) : run x t (lower w n+t-i)=x (lower w n-i) := by
    rw [show lower w n+t-i=lower w n-i+t by omega,f _ (by omega)]
  change Store (run x t) (lower w n+t) false d
  rw [Store,same _ (by decide),same _ (by decide),same _ (by decide),same _ (by decide)]
  exact r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
