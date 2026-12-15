import Rule30.DoubleLiveRouteParityGate

/-!
The actual pair count determines the controller at every pass
boundary. An even pass leaves the quotient's parity in that bit.
An odd pass brings the bit to site 1 beside the dyadic veto.
-/
namespace Rule30.Two.Scale.Switch

def time (mode : Bool) (m k e : Nat) := scan 1 m k (stage mode k) e
def unitTime (mode : Bool) (m k : Nat) := stride 1 m k (stage mode k)

structure At (mode : Bool) (m n k d x e : Nat) (z : Row) : Prop where
  row : Ready mode m n z
  fit : n≤m
  limit : k≤m.log2
  input : n=2^k*d
  mass : e+x=base 1^(stage mode k)*d

variable {mode : Bool} {m n k d x y e : Nat} {z : Row}

theorem distance (mode : Bool) (m k e : Nat) :
    time mode m k (e+1)=time mode m k e+unitTime mode m k :=
  Scale.distance _ _ _ _ _

theorem At.space (_a : At mode m n k d x e z) (f : Bool) :
    rate 1 f<unitTime mode m k := by
  have := step_pos 1 m k (stage mode k)
  unfold rate unitTime stride base
  split <;> omega

theorem At.width (a : At mode m n k d x e z) :
    scale 1 m k (stage mode k)*e+scale 1 m k (stage mode k)*x=size 1 m n := by
  have g : stage mode k≤k := by unfold stage;split <;> omega
  have l := a.limit
  rw [← Nat.mul_add,a.mass,scale,size,stretch,a.input]
  have q : base 1^(m.log2+1-stage mode k)*base 1^(stage mode k)=base 1^(m.log2+1) := by
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [← q]
  ac_rfl

theorem At.le (a : At mode m n k d x e z) :
    scale 1 m k (stage mode k)*e≤size 1 m n := by have := a.width;omega

theorem At.test (a : At mode m n k d x e z) :
    positive (run z (time mode m k e))=decide (0<x) := by
  rw [time,scan,a.row.read a.fit a.le a.limit,decide_eq_decide,← a.width]
  simp [Nat.mul_pos_iff_of_pos_left (step_pos 1 m k (stage mode k))]

theorem At.debit (a : At mode m n k d (x+1) e z) : At mode m n k d x (e+1) z := by
  have h := a.mass
  exact ⟨a.row,a.fit,a.limit,a.input,by omega⟩

theorem At.closed (a : At mode m n k d 0 e z) :
    time mode m k e=endTick 1 m n k := by
  have g := a.width
  rw [Nat.mul_zero,Nat.add_zero] at g
  rw [time,scan,g,endTick]

theorem At.parity (a : At mode m n k d 0 e z) : Val n k ↔ e%2=1 := by
  have r := a.mass
  rw [Nat.add_zero] at r
  rw [a.input,val_mul,r,factor]

theorem At.next (a : At mode m n k d 0 (2*(y+1)) z) :
    ∃ r, At mode m n (k+1) r (rate 1 (fast mode k d)*(y+1)) 0 z ∧
      bit k d (y+1)=initialBit (k+1) r := by
  have h := a.mass
  rw [Nat.add_zero] at h
  have g := congrArg (fun j => j%2) h
  dsimp only at g
  rw [factor] at g
  have w : d≠0 := by intro j;rw [j,Nat.mul_zero] at h;omega
  obtain ⟨r,rfl⟩ : ∃ r, d=2*(r+1) := ⟨d/2-1,by omega⟩
  have f : n=2^(k+1)*(r+1) := by rw [a.input,Nat.pow_succ,Nat.mul_assoc]
  have t : y+1=base 1^(stage mode k)*(r+1) := by
    apply Nat.mul_left_cancel (show 0<2 by decide)
    rw [h];ac_rfl
  have b := Nat.le_trans (Nat.le_mul_of_pos_right (2^(k+1)) (Nat.succ_pos r))
    (Nat.le_trans (Nat.le_of_eq f.symm) a.fit)
  have l := Nat.pow_pos (n:=k+1) (by decide : 0<2)
  have q := update k (r+1) (y+1) mode t
  refine ⟨r+1,⟨a.row,a.fit,(Nat.le_log2 (show m≠0 by omega)).mpr b,f,?_⟩,q.2⟩
  rw [Nat.zero_add,q.1,t]
  cases mode
  · simp [rate,stage]
  simp only [rate,stage,if_true,Nat.pow_succ]
  ac_rfl

theorem At.early (a : At mode m n k d x e z) (t : Nat)
    (l : time mode m k e≤t) (v : t<endTick 1 m n k+59) : ¬Halve.alarm.fires (run z t) := by
  rw [a.row.event a.fit]
  rintro ⟨r,_,_,rfl⟩
  by_cases g : r<k
  · have := Halve.before _ (fits 1 a.fit) g (scale 1 m k (stage mode k)*e)
    unfold time scan endTick at *;omega
  by_cases h : k<r
  · have := Halve.before _ (fits 1 a.fit) h (size 1 m n)
    unfold endTick at *;omega
  rw [show r=k by omega] at v;omega

theorem At.moving (a : At mode m n k d (x+1) e z) (t : Nat) (v : t<unitTime mode m k) :
    ¬Halve.alarm.fires (run (run z (time mode m k e)) t) := by
  rw [← run_add]
  have s := a.debit.le
  have r := distance mode m k e
  apply a.early _ (by omega)
  have b : time mode m k (e+1)≤endTick 1 m n k := by
    unfold time scan endTick Halve.tick Halve.point;omega
  omega

theorem At.turn (a : At mode m n k d 0 (2*(y+1)) z) :
    time mode m k (2*(y+1))<time mode m (k+1) 0 ∧
    ∀ t, time mode m k (2*(y+1))≤t → t<time mode m (k+1) 0 →
      ¬Halve.alarm.fires (run z t) := by
  rw [a.closed]
  have g := Halve.before _ (fits 1 a.fit) (show k<k+1 by omega) 0
  unfold time scan
  rw [Nat.mul_zero]
  refine ⟨by unfold endTick;omega,?_⟩
  intro t l r
  rw [a.row.event a.fit]
  rintro ⟨i,h,_,rfl⟩
  by_cases b : k<i
  · have c := Nat.mul_le_mul_left (Halve.width (cap 1 m)) (show k+1≤i by omega)
    unfold endTick Halve.tick Halve.point at *;omega
  have := h.not_lower a.input
  rw [show i=k by omega,a.parity] at h
  omega

theorem At.empty (a : At mode m n k d 0 0 z) : ¬Halve.alarm.eventually z := by
  have r := a.mass
  have v := Nat.pow_pos (n:=stage mode k) (base_pos 1)
  have g : d=0 := by
    by_cases t : d=0
    · exact t
    have := Nat.mul_pos v (show 0<d by omega)
    omega
  rintro ⟨t,s⟩
  obtain ⟨j,b,_⟩ := (a.row.event a.fit _).mp s
  simp [a.input,g,Val] at b

theorem At.gate (a : At mode m n k d 0 (2*y+1) z) :
    Switch.gate mode k (n/2^k)=bit k d y := by
  have h := a.mass
  rw [Nat.add_zero] at h
  rw [a.input,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2)),gate_eq h]

theorem At.physical (a : At mode m n k d 0 (2*y+1) z) :
    run z (time mode m k (2*y+1)+58) 1=bit k d y := by
  rw [a.closed,a.row.live_gate a.fit (a.parity.mpr (by omega)),a.gate]

/-- Every zero instruction, including every actual swap, brings the
source controller to this same physical site and fixed delay. -/
theorem At.observed {r : Bool} (a : At mode m n k d 0 (Halve.used y r) z) :
    run z (time mode m k (Halve.used y r)+58) 1=bit k d y := by
  cases r
  · have g : 2*y=base 1^(stage mode k)*d := a.mass
    have l := congrArg (fun x => x%2) g
    dsimp only at l
    rw [factor] at l
    obtain ⟨w,rfl⟩ : ∃ w, d=2*w := ⟨d/2,by omega⟩
    have h : y=base 1^(stage mode k)*w := by
      apply Nat.mul_left_cancel (show 0<2 by decide)
      rw [g];ac_rfl
    rw [a.closed,a.row.live_column a.fit a.limit,a.input,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2)),(update k w y mode h).2]
    simp [stripe,initialBit]
  exact a.physical

theorem At.accept (a : At mode m n k d 0 (2*y+1) z) (l : bit k d y=true) :
    Halve.alarm.fires (run z (time mode m k (2*y+1)+59)) ∧
    ∀ t<59, ¬Halve.alarm.fires (run (run z (time mode m k (2*y+1))) t) := by
  refine ⟨(a.row.event a.fit _).mpr ⟨k,a.parity.mpr (by omega),a.gate.trans l,
    by rw [a.closed]⟩,?_⟩
  intro t g
  rw [← run_add]
  exact a.early _ (by omega) (by rw [a.closed];omega)

theorem At.reject (a : At mode m n k d 0 (2*y+1) z) (l : bit k d y=false) :
    ¬Halve.alarm.eventually z := by
  rintro ⟨t,s⟩
  obtain ⟨j,b,g,_⟩ := (a.row.event a.fit _).mp s
  rw [b.unique (a.parity.mpr (by omega)),a.gate,l] at g
  contradiction

end Rule30.Two.Scale.Switch
