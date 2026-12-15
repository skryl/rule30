import Rule30.DoubleLiveRouteModTape

/-!
The control state selects the next physical stride. At every
completed transfer the one-hot block is available strictly before
the next pass, with complete detector silence throughout the gap.
-/
namespace Rule30.Two.Scale.Modular

def time (a : Code) (m k d e : Nat) := scan (power a) m k (growth a k d) e
def unitTime (a : Code) (m k d : Nat) := stride (power a) m k (growth a k d)

structure At (a : Code) (m n k d x e : Nat) (z : Row) : Prop where
  board : Ready a m n z
  height : k≤m.log2
  input : n=2^k*d
  book : e+x=mass a k d

variable {a : Code} {m n k d x e y : Nat} {z : Row}

theorem distance (a : Code) (m k d e : Nat) :
    time a m k d (e+1)=time a m k d e+unitTime a m k d :=
  Scale.distance _ _ _ _ _

theorem At.space (b : At a m n k d x e z) (f : Bool) :
    rate (power a) f<unitTime a m k d := by
  have h := Nat.le_trans (limit a k d) b.height
  let p := power a
  have w : base p≤base p^(m.log2+1-growth a k d) :=
    Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
      (Nat.pow_le_pow_right (base_pos _) (by omega))
  have l := Nat.le_trans w (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=k) (by decide : 0<2)))
  have g := base_pos p
  unfold p at *
  unfold rate unitTime stride scale
  split <;> omega

theorem At.width (b : At a m n k d x e z) :
    scale (power a) m k (growth a k d)*e+scale (power a) m k (growth a k d)*x=
    size (power a) m n := by
  have h := Nat.le_trans (limit a k d) b.height
  rw [← Nat.mul_add,b.book,mass,scale,size,stretch,b.input]
  have f : base (power a)^(m.log2+1-growth a k d)*base (power a)^(growth a k d)=
      base (power a)^(m.log2+1) := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [← f];ac_rfl

theorem At.le (b : At a m n k d x e z) :
    scale (power a) m k (growth a k d)*e≤size (power a) m n := by
  have := b.width;omega

theorem At.test (b : At a m n k d x e z) :
    Stripes.positive (run z (time a m k d e))=decide (0<x) := by
  rw [time,scan,Stripes.Ready.read b.board.row (Nat.le_of_lt b.board.fit) b.le b.height,
    decide_eq_decide,← b.width]
  simp [Nat.mul_pos_iff_of_pos_left (step_pos (power a) m k (growth a k d))]

theorem At.debit (b : At a m n k d (x+1) e z) : At a m n k d x (e+1) z := by
  have := b.book
  exact ⟨b.board,b.height,b.input,by omega⟩

theorem At.closed (b : At a m n k d 0 e z) :
    time a m k d e=endTick (power a) m n k := by
  have h := b.width
  rw [Nat.mul_zero,Nat.add_zero] at h
  rw [time,scan,h,endTick]

theorem At.parity (b : At a m n k d 0 e z) : Val n k ↔ e%2=1 := by
  have h := b.book
  rw [Nat.add_zero] at h
  rw [b.input,val_mul,h,Modular.parity]

theorem At.next (b : At a m n k d 0 (2*(y+1)) z) :
    ∃ r, At a m n (k+1) r (rate (power a) (quick a k d)*(y+1)) 0 z ∧
      key a (k+1) r=a.reload (key a k d) (phase a (y+1)) := by
  have h := b.book
  rw [Nat.add_zero] at h
  have f := Modular.parity a k d
  rw [← h] at f
  have g : d≠0 := by intro e;rw [e,mass,Nat.mul_zero] at h;omega
  obtain ⟨r,rfl⟩ : ∃ r, d=2*(r+1) := ⟨d/2-1,by omega⟩
  have v : n=2^(k+1)*(r+1) := by rw [b.input,Nat.pow_succ,Nat.mul_assoc]
  have c := Nat.le_trans (Nat.le_mul_of_pos_right (2^(k+1)) (Nat.succ_pos r))
    (Nat.le_trans (Nat.le_of_eq v.symm) (Nat.le_of_lt b.board.fit))
  have l := Nat.pow_pos (n:=k+1) (by decide : 0<2)
  refine ⟨r+1,⟨b.board,(Nat.le_log2 (show m≠0 by omega)).mpr c,v,?_⟩,?_⟩
  · rw [Nat.zero_add,mass_next,← h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [advance,← h,Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem At.early (b : At a m n k d x e z) (t : Nat)
    (h : t<endTick (power a) m n k+59) : ¬Halve.alarm.fires (run z t) := by
  rw [b.board.event]
  rintro ⟨i,v,_,rfl⟩
  have := Nat.mul_le_mul_left (Halve.width (cap (power a) m)) (v.not_lower b.input)
  unfold endTick Halve.tick Halve.point at *
  omega

theorem At.moving (b : At a m n k d (x+1) e z) (t : Nat) (l : t<unitTime a m k d) :
    ¬Halve.alarm.fires (run (run z (time a m k d e)) t) := by
  rw [← run_add]
  have h := b.debit.le
  have u := distance a m k d e
  apply b.early
  have g : time a m k d (e+1)≤endTick (power a) m n k := by
    unfold time scan endTick Halve.tick Halve.point;omega
  omega

theorem At.even (b : At a m n k d 0 (2*y) z) :
    let w := run z (time a m k d (2*y))
    decoder a w=a.reload (key a k d) (phase a y) ∧ signal w=a.fast (decoder a w) := by
  have h := b.book
  rw [Nat.add_zero] at h
  dsimp only
  rw [b.closed,b.board.decoder b.height b.input,b.board.signal b.height b.input,
    gate_even h.symm,← h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨rfl,rfl⟩

theorem At.empty (b : At a m n k d 0 0 z) : ¬Halve.alarm.eventually z := by
  have h := b.book
  have g : d=0 := by
    by_cases w : d=0
    · exact w
    have := Nat.mul_pos (Nat.pow_pos (n:=growth a k d) (base_pos (power a))) (show 0<d by omega)
    unfold mass at h;omega
  rintro ⟨t,l⟩
  obtain ⟨j,v,_⟩ := (b.board.event _).mp l
  simp [b.input,g,Val] at v

theorem At.odd (b : At a m n k d 0 (2*y+1) z) :
    signal (run z (time a m k d (2*y+1)))=a.accept (key a k d) (phase a y) ∧
    ∀ t, Halve.alarm.fires (run z t) ↔
      a.accept (key a k d) (phase a y)=true ∧ t=time a m k d (2*y+1)+59 := by
  have h := b.book
  rw [Nat.add_zero] at h
  have u := gate_odd h.symm
  rw [b.closed,b.board.signal b.height b.input,u]
  refine ⟨rfl,fun t => ?_⟩
  have f := b.parity.mpr (by omega)
  rw [b.board.event]
  constructor
  · rintro ⟨i,v,g,rfl⟩
    rw [v.unique f] at g ⊢
    rw [b.input,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2)),u] at g
    exact ⟨g,rfl⟩
  rintro ⟨g,rfl⟩
  exact ⟨k,f,by rw [b.input,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2)),u,g],rfl⟩

end Rule30.Two.Scale.Modular
