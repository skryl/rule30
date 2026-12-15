import Rule30.DoubleLiveRouteScaleTape

/-!
The input grid has a single, fixed scale. Each fast pass changes the
stride used by the next pass, while a slow pass simply doubles it.
The program can make the choice independently on every turn. A test
always uses the same two physical cells.
-/
namespace Rule30.Two.Scale

def rate (p : Nat) (fast : Bool) := if fast then base p else 1
def lift (u : Nat) (fast : Bool) := if fast then u+1 else u

def scale (p m k u : Nat) := base p^(m.log2+1-u)*2^k
def stride (p m k u : Nat) := 128*scale p m k u
def scan (p m k u e : Nat) := Halve.tick (cap p m) k (scale p m k u*e)

theorem rate_pos (p : Nat) (fast : Bool) : 0<rate p fast := by
  cases fast
  · exact Nat.zero_lt_succ _
  exact base_pos _

theorem odd (p u : Nat) : base p^u%2=1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,show base p%2=1 by unfold base;omega]

theorem distance (p m k u e : Nat) :
    scan p m k u (e+1)=scan p m k u e+stride p m k u := by
  simp only [scan,Halve.tick,Halve.point,Nat.mul_succ,stride,← Nat.add_assoc,Nat.mul_add]

theorem step_pos (p m k u : Nat) : 0<scale p m k u :=
  Nat.mul_pos (Nat.pow_pos (base_pos _)) (Nat.pow_pos (by decide))

/-- k is the number of complete passes, u the number that chose the
larger rate, x the active register and e the units already consumed. -/
structure At (p m n k u x e : Nat) (z : Row) : Prop where
  row : Ready p m n z
  fit : n≤m
  limit : k≤m.log2
  grows : u≤k
  mass : ∃ d, n=2^k*d ∧ e+x=base p^u*d

variable {p m n k u x y e : Nat} {z : Row}

theorem At.space (a : At p m n k u x e z) (fast : Bool) :
    rate p fast<stride p m k u := by
  have v := a.limit
  have g := a.grows
  have l : base p≤base p^(m.log2+1-u) :=
    Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm) (Nat.pow_le_pow_right (base_pos _) (by omega))
  have h := Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=k) (by decide : 0<2)))
  have b := base_pos p
  unfold rate stride scale
  split <;> omega

theorem At.width (a : At p m n k u x e z) :
    scale p m k u*e+scale p m k u*x=size p m n := by
  obtain ⟨d,h,r⟩ := a.mass
  have l := a.limit
  have g := a.grows
  rw [← Nat.mul_add,r,scale,size,stretch,h]
  have q : base p^(m.log2+1-u)*base p^u=base p^(m.log2+1) := by
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [← q]
  ac_rfl

theorem At.le (a : At p m n k u x e z) : scale p m k u*e≤size p m n := by
  have := a.width;omega

theorem At.test (a : At p m n k u x e z) :
    Halve.positive (run z (scan p m k u e))=decide (0<x) := by
  rw [scan,a.row.read a.fit a.le a.limit,decide_eq_decide,← a.width]
  simp [Nat.mul_pos_iff_of_pos_left (step_pos p m k u)]

theorem At.debit (a : At p m n k u (x+1) e z) : At p m n k u x (e+1) z := by
  obtain ⟨d,h,r⟩ := a.mass
  exact ⟨a.row,a.fit,a.limit,a.grows,d,h,by omega⟩

theorem At.closed (a : At p m n k u 0 e z) :
    scan p m k u e=endTick p m n k := by
  have g := a.width
  rw [Nat.mul_zero,Nat.add_zero] at g
  rw [scan,g,endTick]

theorem At.parity (a : At p m n k u 0 e z) : Val n k ↔ e%2=1 := by
  obtain ⟨d,h,r⟩ := a.mass
  rw [Nat.add_zero] at r
  rw [h,val_mul,r,Nat.mul_mod,odd]
  omega

/-- The proof accepts both possible reload rates. It uses no list of
predicted turns and no precomputed quotient on the data train. -/
theorem At.next (a : At p m n k u 0 (2*(y+1)) z) (fast : Bool) :
    At p m n (k+1) (lift u fast) (rate p fast*(y+1)) 0 z := by
  obtain ⟨d,h,r⟩ := a.mass
  rw [Nat.add_zero] at r
  have g := congrArg (fun x => x%2) r
  dsimp only at g
  rw [Nat.mul_mod (base p^u),odd] at g
  have w : d≠0 := by intro b;rw [b,Nat.mul_zero] at r;omega
  obtain ⟨j,rfl⟩ : ∃ j, d=2*(j+1) := ⟨d/2-1,by omega⟩
  have f : n=2^(k+1)*(j+1) := by rw [h,Nat.pow_succ,Nat.mul_assoc]
  have t : y+1=base p^u*(j+1) := by
    apply Nat.mul_left_cancel (show 0<2 by decide)
    rw [r];ac_rfl
  have b := Nat.le_trans (Nat.le_mul_of_pos_right (2^(k+1)) (Nat.succ_pos j))
    (Nat.le_trans (Nat.le_of_eq f.symm) a.fit)
  have l := Nat.pow_pos (n:=k+1) (by decide : 0<2)
  refine ⟨a.row,a.fit,(Nat.le_log2 (show m≠0 by omega)).mpr b,?_,j+1,f,?_⟩
  · have := a.grows
    unfold lift;split <;> omega
  rw [Nat.zero_add,t]
  cases fast
  · simp [rate,lift]
  simp only [rate,lift,if_true,Nat.pow_succ]
  ac_rfl

theorem At.early (a : At p m n k u x e z) (t : Nat)
    (l : scan p m k u e≤t) (v : t<endTick p m n k+59) : ¬Halve.alarm.fires (run z t) := by
  rw [a.row.event a.fit]
  rintro ⟨r,_,_,rfl⟩
  by_cases g : r<k
  · have := Halve.before _ (fits p a.fit) g (scale p m k u*e)
    unfold scan endTick at *;omega
  by_cases d : k<r
  · have := Halve.before _ (fits p a.fit) d (size p m n)
    unfold endTick at *;omega
  rw [show r=k by omega] at v;omega

theorem At.moving (a : At p m n k u (x+1) e z) (t : Nat) (v : t<stride p m k u) :
    ¬Halve.alarm.fires (run (run z (scan p m k u e)) t) := by
  rw [← run_add]
  have s := a.debit.le
  have r := distance p m k u e
  apply a.early _ (by omega)
  have b : scan p m k u (e+1)≤endTick p m n k := by
    unfold scan endTick Halve.tick Halve.point;omega
  omega

theorem At.turn (a : At p m n k u 0 (2*(y+1)) z) (fast : Bool) :
    scan p m k u (2*(y+1))<scan p m (k+1) (lift u fast) 0 ∧
    ∀ t, scan p m k u (2*(y+1))≤t → t<scan p m (k+1) (lift u fast) 0 →
      ¬Halve.alarm.fires (run z t) := by
  rw [a.closed]
  have g := Halve.before _ (fits p a.fit) (show k<k+1 by omega) 0
  unfold scan
  rw [Nat.mul_zero]
  refine ⟨by unfold endTick;omega,?_⟩
  intro t l r
  rw [a.row.event a.fit]
  rintro ⟨i,h,_,rfl⟩
  by_cases d : k<i
  · have c := Nat.mul_le_mul_left (Halve.width (cap p m)) (show k+1≤i by omega)
    unfold endTick Halve.tick Halve.point at *;omega
  by_cases q : i<k
  · have c := Halve.before _ (fits p a.fit) q (size p m n)
    unfold endTick at *;omega
  rw [show i=k by omega,a.parity] at h
  omega

theorem At.empty (a : At p m n k u 0 0 z) : ¬Halve.alarm.eventually z := by
  obtain ⟨d,h,r⟩ := a.mass
  have v := Nat.pow_pos (n:=u) (base_pos p)
  have g : d=0 := by
    by_cases t : d=0
    · exact t
    have := Nat.mul_pos v (show 0<d by omega)
    omega
  rw [g,Nat.mul_zero] at h
  rintro ⟨t,s⟩
  obtain ⟨j,b,_⟩ := (a.row.event a.fit _).mp s
  simp [h,Val] at b

theorem At.accept (a : At p m n k u 0 (2*y+1) z) (l : k%2=0) :
    Halve.alarm.fires (run z (scan p m k u (2*y+1)+59)) ∧
    ∀ t<59, ¬Halve.alarm.fires (run (run z (scan p m k u (2*y+1))) t) := by
  refine ⟨(a.row.event a.fit _).mpr ⟨k,a.parity.mpr (by omega),l,by rw [a.closed]⟩,?_⟩
  intro t g
  rw [← run_add]
  exact a.early _ (by omega) (by rw [a.closed];omega)

theorem At.reject (a : At p m n k u 0 (2*y+1) z) (l : k%2≠0) :
    ¬Halve.alarm.eventually z := by
  rintro ⟨t,s⟩
  obtain ⟨j,b,g,_⟩ := (a.row.event a.fit _).mp s
  rw [b.unique (a.parity.mpr (by omega))] at g
  exact l g

end Rule30.Two.Scale
