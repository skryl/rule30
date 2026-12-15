import Rule30.DoubleLiveRouteParityTape

/-!
The program toggles one bit per completed pair. At the final odd
transfer the geometric stripe equals the resulting bit. This section
proves the arithmetic identity and a physical one-cell intervention
which changes the subsequent firing set for all time.
-/
namespace Rule30.Two.Scale.Switch
open Double.Live

def odd (x : Nat) := decide (x%2=1)
def stage (mode : Bool) (k : Nat) := if mode then k else 0
def initialBit (k d : Nat) := decide (k=0 ∨ d%2=0)
def fast (mode : Bool) (k d : Nat) := mode && initialBit k d
def bit (k d y : Nat) := initialBit k d ^^ odd y

theorem odd_next (j : Nat) : odd (j+1)=(!odd j) := by
  unfold odd
  by_cases a : j%2=1
  · rw [decide_eq_true a,decide_eq_false (by omega)];rfl
  rw [decide_eq_false a,decide_eq_true (by omega)];rfl

theorem bit_next (k d y : Nat) : bit k d (y+1)=(!bit k d y) := by
  rw [bit,bit,odd_next]
  cases initialBit k d <;> cases odd y <;> rfl

theorem factor (u d : Nat) : base 1^u*d%2=d%2 := by
  rw [Nat.mul_mod,Scale.odd];omega

private theorem triple (n : Nat) (e : n%2=1) : odd (n*base 1/2)=(!odd (n/2)) := by
  unfold odd base
  by_cases b : n/2%2=1
  · rw [decide_eq_true b,decide_eq_false (by omega)];rfl
  rw [decide_eq_false b,decide_eq_true (by omega)];rfl

theorem half (u d : Nat) (e : d%2=1) :
    odd (base 1^u*d/2)=(odd (d/2) ^^ odd u) := by
  induction u with
  | zero => simp [odd]
  | succ u ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm (base 1^u) (base 1) d,
      triple _ ((factor u d).trans e),ih,odd_next]
    cases odd (d/2) <;> cases odd u <;> rfl

variable {mode : Bool} {m n k d y : Nat} {z : Row}

theorem gate_eq (h : 2*y+1=base 1^(stage mode k)*d) :
    gate mode k d=bit k d y := by
  have e := congrArg (fun j => j%2) h
  dsimp only at e
  rw [factor] at e
  have a : d%2=1 := by omega
  have r := half (stage mode k) d a
  rw [← h,show (2*y+1)/2=y by omega] at r
  have b : initialBit k d=decide (k=0) := by simp [initialBit,a]
  have s : odd (stage mode k)=(mode && decide (k%2=1)) := by
    cases mode <;> simp [stage,odd]
  rw [gate,bit,b,r,s,Bool.xor_assoc,odd]

/-- Conversely an even transfer enters its next stage with exactly
the new phase bit obtained by toggling once per actual pair. -/
theorem update (k d y : Nat) (mode : Bool) (h : y=base 1^(stage mode k)*d) :
    fast mode k (2*d)=mode ∧ bit k (2*d) y=initialBit (k+1) d := by
  have u : initialBit k (2*d)=true := decide_eq_true (by omega)
  rw [fast,bit,u,Bool.and_true,h,odd,factor,initialBit]
  by_cases b : d%2=1
  · rw [decide_eq_true b,decide_eq_false (by omega)];exact ⟨rfl,rfl⟩
  rw [decide_eq_false b,decide_eq_true (by omega)];exact ⟨rfl,rfl⟩

theorem Ready.live_column (a : Ready mode m n z) (h : n≤m) (l : k≤m.log2) :
    run z (endTick 1 m n k+58) 1=stripe mode k (n/2^k) := by
  have t : endTick 1 m n k=64*slot m k (size 1 m n) := by
    unfold endTick Halve.tick slot;omega
  rw [t,Route.first a,(ruler_at mode (fits 1 h) (Nat.le_trans l (logs 1 m))).1,
    size,Nat.mul_div_cancel_left _ (long _ _)]

theorem Ready.live_gate (a : Ready mode m n z) (h : n≤m) (v : Val n k) :
    run z (endTick 1 m n k+58) 1=gate mode k (n/2^k) := by
  rw [a.live_column h (v.limit h),stripe,if_neg (by have := v.2;omega)]

/-- Only site one is changed, at the actual terminal test. In either
direction there is no later false alarm. -/
theorem Ready.steer (a : Ready mode m n z) (h : n≤m) (v : Val n k) (u : Bool) (t : Nat) :
    Halve.alarm.fires (run (Route.write (run z (endTick 1 m n k+58)) u) t) ↔
      t=1 ∧ u=true := by
  let i := slot m k (size 1 m n)
  let b : Train := fun j => if j=i then u else ruler mode m j
  let w : Row := fun j => if j≤0 then seed b (operand m n) 0 j else z j
  have a' : Fits w b (operand m n) := by
    intro j
    rw [show w (-↑j)=seed b (operand m n) 0 (-↑j) by simp [w]]
    exact fits_seed _ _ _ j
  have r : ∀ j>0, z j=w j := by intro j l;simp [w,(show ¬ j≤0 by omega)]
  have g : ∀ j, j≠i → ruler mode m j=b j := by intro j l;simp [b,l]
  have e := Route.write_eq a a' r g
  rw [show b i=u by simp [b],show 64*i=endTick 1 m n k by
    unfold i endTick Halve.tick slot;omega] at e
  have veto : Veto m b := by
    intro j x l c
    rw [show b (slot m j x+1)=ruler mode m (slot m j x+1) by
      exact if_neg (by unfold i slot;omega)]
    exact (ruler_at _ l c).2
  rw [e,← run_add,qualified a' veto h]
  constructor
  · rintro ⟨j,s,f,d⟩
    rw [s.unique v] at f d
    exact ⟨by omega,by simpa [b,i] using f⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨k,v,by simp [b,i],rfl⟩

end Rule30.Two.Scale.Switch
