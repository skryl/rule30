import Rule30.DoubleRelayBobbinCrossRun

/-! Both packed controls now select odd, nonzero multipliers. A dyadic
perturbation in either register passes through arbitrarily many complete
rounds without affecting earlier choices in either register. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false

def free : Control := ⟨3,3⟩
abbrev Choice := Bool × Bool
def control (s : State) : Choice := ((mid free s).p,(turn free s).p)
def trace (s : State) (k : Nat) := control (state free s k)

def boost (s : State) (k a b : Nat) : State :=
  ⟨s.p,s.x+2^k*a,s.y+2^k*b⟩

theorem oddScale (p q : Bool) (x : Nat) :
    rotate p (scale 3 q*x)=rotate p x := by
  have a : scale 3 q*x%2=x%2 := by cases q <;> simp [scale] <;> omega
  rw [rotate,rotate,a]

theorem formulas (s : State) :
    let q := rotate s.p s.y
    let r := rotate q s.x
    turn free s=⟨r,expand (!q) (scale 3 s.p*s.x),scale 3 r*expand s.p s.y⟩ := by
  dsimp only [turn,finish,mid,free]
  rw [oddScale]

theorem choices (s : State) :
    control s=(rotate s.p s.y,rotate (rotate s.p s.y) s.x) := by
  rw [control,formulas]
  rfl

theorem increasing (s : State) :
    2*s.x≤(turn free s).x ∧ 2*s.y≤(turn free s).y := by
  rw [formulas]
  cases q : rotate (rotate s.p s.y) s.x <;> cases h : s.p <;>
    simp only [expand,scale,h,if_true,Bool.false_eq_true,if_false] <;> omega

theorem growth (s : State) (k : Nat) :
    2^k*s.x≤(state free s k).x ∧ 2^k*s.y≤(state free s k).y := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [successor,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,Nat.mul_assoc]
    have := increasing (state free s k)
    omega

theorem alive (s : State) (h : 0<s.x ∨ 0<s.y) : ¬Stops free s := by
  rw [terminal]
  rintro ⟨k,e⟩
  have z := growth s k
  have a : 0<2^k := Nat.pow_pos (by decide)
  rcases h with h|h
  · have := Nat.mul_pos a h;omega
  have := Nat.mul_pos a h;omega

private theorem expandShift (p : Bool) (x u : Nat) :
    expand p (x+2*u)=expand p x+5*u := by unfold expand;omega

private theorem rotateShift (p : Bool) (x u : Nat) :
    rotate p (x+2*u)=rotate p x := by
  rw [rotate,rotate,show (x+2*u)%2=x%2 by omega]

theorem fixed (s : State) (k a b : Nat) :
    control (boost s (k+1) a b)=control s := by
  rw [choices,choices]
  dsimp only [boost]
  rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,Nat.mul_assoc,
    rotateShift,rotateShift]

theorem liftStep (s : State) (k a b : Nat) :
    turn free (boost s (k+1) a b)=
      boost (turn free s) k (5*scale 3 s.p*a) (5*scale 3 (control s).2*b) := by
  rw [formulas,formulas,choices]
  dsimp only [boost]
  rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,Nat.mul_assoc,
    rotateShift,rotateShift,Nat.mul_add, Nat.mul_left_comm (scale 3 s.p) 2,
    expandShift,expandShift,Nat.mul_add]
  congr 2 <;> ac_rfl

private theorem maskX (p : Bool) (x : Nat) : 5*scale 3 p*x%2=x%2 := by
  cases p <;> simp [scale] <;> omega

theorem lift (s : State) (k a b : Nat) :
    (∀i<k,trace (boost s k a b) i=trace s i) ∧
    ∃u v,u%2=a%2 ∧ v%2=b%2 ∧
      state free (boost s k a b) k=boost (state free s k) 0 u v := by
  induction k generalizing s a b with
  | zero => exact ⟨by intros;omega,a,b,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨f,u,v,l,r,e⟩ := ih (turn free s) (5*scale 3 s.p*a) (5*scale 3 (control s).2*b)
    rw [maskX] at l
    rw [maskX] at r
    refine ⟨?_,u,v,l,r,by rw [state,liftStep,state,e]⟩
    intro i z
    cases i with
    | zero => exact fixed _ _ _ _
    | succ i =>
      rw [trace,state,liftStep,trace,state]
      exact f i (by omega)

end Rule30.DoubleRelay.Bobbin.Cross
