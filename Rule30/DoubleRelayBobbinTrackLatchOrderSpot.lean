import Rule30.DoubleRelayBobbinTrackLatchOrderBand

/-! Accept a fall by a factor strictly between 2^26 and 2^45. No
timestamp information older than the two measured intervals is used. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy.Fifo (Word)
open TrackClock (gap)
set_option Elab.async false

variable {P v : Word} {H : Prop} {launch : Bool} {r : Nat} {y : Nat → Nat}

def Fits (b u w : Nat) := b*u≤w ∧ w≤64*(b*u)

theorem pair (h : Emitter P v H) (q : Accurate 64 (Clock.trace P v launch) y r) (i : Nat) :
    ∃a b : Nat,0<a ∧ 0<b ∧
      Fits b (factor (iterateSource CTS.next (initial P v) (r+i)) + extra launch) (a*y i) ∧
      Fits (b*8) (factor (iterateSource CTS.next (initial P v) (r+i+1)) + extra launch)
        (a*y (i+1)) := by
  obtain ⟨a,c,g,d,f⟩ := q
  refine ⟨a,c*unit (table P) (r+i),g,Nat.mul_pos d (positive _ _),?_,?_⟩
  · have b := f i
    rw [duration h,←Nat.mul_assoc] at b
    exact b
  have l := f (i+1)
  rw [←Nat.add_assoc,duration h,scaled,←Nat.mul_assoc c,←Nat.mul_assoc c] at l
  exact l

private theorem times {a i : Nat} (p : 0<a) :
    Spot y i ↔ 2^26*(a*y (i+1))<a*y i ∧ a*y i<2^45*(a*y (i+1)) := by
  rw [Spot,Nat.mul_left_comm (2^26) a,Nat.mul_left_comm (2^45) a,
      Nat.mul_lt_mul_left p,Nat.mul_lt_mul_left p]

theorem spot_sound (h : Emitter P v H) (q : Accurate 64 (Clock.trace P v launch) y r)
    {i : Nat} (s : Spot y i) : H := by
  apply Classical.byContradiction
  intro n
  obtain ⟨a,b,l,d,u,z⟩ := pair h q i
  have t := (times l).mp s
  have e : extra launch≤21 := by cases launch <;> decide
  unfold Fits at u z
  rcases forbidden h n (r+i) with small|⟨g,w⟩
  · have f := Nat.mul_le_mul_left b (show
        factor (iterateSource CTS.next (initial P v) (r+i))+extra launch≤24 by omega)
    have m : 0<factor (iterateSource CTS.next (initial P v) (r+i+1))+extra launch :=
      Nat.lt_of_lt_of_le (base _) (Nat.le_add_right _ _)
    have k := Nat.le_mul_of_pos_right (b*8) m
    omega
  rw [w] at z
  have c := Nat.mul_le_mul_left b (show 2^59≤
      factor (iterateSource CTS.next (initial P v) (r+i))+extra launch by omega)
  have f := Nat.mul_le_mul_left (b*8) (show 3+extra launch≤24 by omega)
  omega

theorem spot34 (h : Emitter P v H) (q : Accurate 64 (Clock.trace P v launch) y r)
    {j : Nat} (s : iterateSource CTS.next (initial P v) (r+j)=seed P) :
    Spot y (j+34) := by
  obtain ⟨a,b,l,d,u,z⟩ := pair h q (j+34)
  rw [times l]
  rw [←Nat.add_assoc,Code.plus,s] at u
  rw [←Nat.add_assoc r j,iter_next,Code.plus,s,(size34 P).2.2] at z
  have e : extra launch≤21 := by cases launch <;> decide
  have t := size34 P
  have f := Nat.mul_le_mul_left b (show 2^41≤
      factor (iterateSource CTS.next (seed P) 34)+extra launch by omega)
  have g := Nat.mul_le_mul_left b (show
      factor (iterateSource CTS.next (seed P) 34)+extra launch≤2^42+21 by omega)
  have k := Nat.mul_le_mul_left (b*8) (show 3+extra launch≤24 by omega)
  have o := Nat.mul_le_mul_left (b*8) (show 3≤3+extra launch by omega)
  unfold Fits at u z
  omega

theorem spot (h : Emitter P v H) (q : Accurate 64 (Clock.trace P v launch) y r)
    (t : Nat) : (∃i,t≤i ∧ Spot y i) ↔ H := by
  constructor
  · rintro ⟨_,_,g⟩;exact spot_sound h q g
  intro g
  obtain ⟨j,k⟩ := h.stable g
  refine ⟨j+40*t+39*r+34,by omega,spot34 h q ?_⟩
  rw [show r+(j+40*t+39*r)=j+40*(t+r) by omega]
  exact (k _).1

/-- Once the cycle has begun, any 42 consecutive timestamps suffice.
The window need not be aligned and contains 40 possible start positions. -/
theorem spot_window (h : Emitter P v H) (q : Accurate 64 (Clock.trace P v launch) y r) :
    (∃t,∀m,t≤m → ∃i,m≤i ∧ i<m+40 ∧ Spot y i) ↔ H := by
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨_,_,_,z⟩ := u t (Nat.le_refl _)
    exact spot_sound h q z
  intro g
  obtain ⟨j,k⟩ := h.stable g
  let b := j+39*r
  refine ⟨b,?_⟩
  intro m a
  let n := (m-b+5)/40
  have l : iterateSource CTS.next (initial P v) (r+(b+40*n))=seed P := by
    rw [show r+(b+40*n)=j+40*(r+n) by unfold b;omega]
    exact (k _).1
  exact ⟨b+40*n+34,by unfold n;omega,by unfold n;omega,spot34 h q l⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed_spot (q : Accurate 64 (Clock.trace Fixed.P (Fixed.word p s) launch) y r)
    (t : Nat) : (∃i,t≤i ∧ Spot y i) ↔ Halts (Two.step p) (Two.stopped p) s :=
  spot (Fixed.correct p s) q t

theorem script_spot (q : Accurate 64 (Clock.trace Script.P (Script.word p s) launch) y r)
    (t : Nat) : (∃i,t≤i ∧ Spot y i) ↔ Halts (Two.step p) (Two.stopped p) s :=
  spot (Script.correct p s) q t

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
