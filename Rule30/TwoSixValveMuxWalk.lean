import Rule30.TwoSixValveMuxScout

/-!
A scanner can visit calibration candidates at unit speed. The
routed comparison requests themselves pose a different problem.
Even the first period contains west-to-east visits that no
single unit-speed walker can make in the moving frame.
-/
namespace Rule30.Two.Six.Valve.Mux.Walk
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

/-- A position relative to a frame moving right one cell per tick. -/
def UnitSpeed (w : Nat → Int) :=
  ∀ t, w t-2 ≤ w (t+1) ∧ w (t+1) ≤ w t

def scan (j : Int) (i t : Nat) : Int := j-↑(t/2^i)

theorem mobile (j : Int) (i : Nat) : UnitSpeed (scan j i) := by
  intro t
  have h := Nat.two_pow_pos i
  have mono : ∀ a b : Nat, a≤b → a/2^i≤b/2^i := fun a _ l =>
    (Nat.le_div_iff_mul_le h).mpr (Nat.le_trans (Nat.div_mul_le_self a _) l)
  have e := mono t (t+1) (by omega)
  have f := mono (t+1) (t+2^i) (by omega)
  rw [Nat.add_div_right _ h] at f
  unfold scan
  omega

theorem position (j : Int) (i n : Nat) : scan j i (2^i*n)=j-↑n := by
  rw [scan,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

variable {s : Board} {r : Tape} {i j k a R n : Nat} {w : Nat → Int}

/-- Candidate stays under a radius-one scanner even on the final
tick, when it takes the next candidate as well. This includes every
tick needed for the latch delay register. -/
theorem covers_interval (j : Int) (i n t : Nat)
    (a : 2^i*n≤t) (b : t≤2^i*(n+1)) :
    scan j i t=j-↑n ∨ scan j i t+1=j-↑n := by
  by_cases z : t=2^i*(n+1)
  · right;rw [z,position];omega
  have e : t/2^i=n := Nat.div_eq_of_lt_le
    (by rw [Nat.mul_comm];exact a) (by rw [Nat.mul_comm];omega)
  left;rw [scan,e]

/-- The next stage starts at the exact final scanner position.
The transition consumes one physical tick. -/
theorem handoff {u : Scout.Line} {t : Nat} {k : Int} (h : Scout.Sound s u)
    (e : Scout.Search s u (u.prev-1) 0 t k) :
    let v := Scout.add s u t k
    scan (u.prev-1) u.width t=scan (v.prev-1) v.width 0 := by
  obtain ⟨z,rfl⟩ := e.unique h.find
  have l := h.start
  dsimp only
  rw [z,position]
  simp only [scan,Nat.zero_div,Int.natCast_zero,Int.sub_zero,Scout.Line.prev,Scout.add,
    Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_true]
  unfold Scout.gap Scout.Line.prev
  unfold Scout.Line.prev at l
  omega

theorem back (h : UnitSpeed w) (e : i≤j) : w j≤w i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le e
  induction u with
  | zero => exact Int.le_refl _
  | succ u ih => exact Int.le_trans (h (i+u)).2 (ih (by omega))

/-- Time of a request at level j before the first
post-start calibration period ends. -/
def dueAt (i j : Nat) := 2^i-2^j-i+slot j

theorem fits_in (l : j<i) : 2^j+i≤2^i := by
  have u := Nat.pow_le_pow_right (show 0<2 by decide) (show j≤i-1 by omega)
  have y := Nat.lt_two_pow_self (n:=i-1)
  have v := Nat.pow_succ 2 (i-1)
  rw [show (i-1).succ=i by omega] at v
  omega

theorem demand (h : Calibrated s) (g : Locked s r i a) (l : j<i) :
    dueAt i j<2^i ∧
    requests (physical s (a+i)) r (fun _ => true) j (dueAt i j)=true := by
  have x := fits_in l
  have y := fits j
  have z := Nat.two_pow_pos j
  rw [dueAt,passes,show a+i+(2^i-2^j-i)=a+(2^i-2^j) by omega]
  exact ⟨by omega,rfl,(aligned h (i:=j) (fun d e => g _ (by omega)) _).mpr
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_of_lt l)) (Nat.dvd_refl _))⟩

theorem reverse (u : 2≤j) (l : j<k) (v : k<i) : dueAt i k<dueAt i j := by
  have x := fits_in (show j<i by omega)
  have y := fits_in v
  have z := fits k
  have e := Nat.pow_le_pow_right (show 0<2 by decide) (show j≤k-1 by omega)
  have a := Nat.lt_two_pow_self (n:=k-3)
  have b : 2^(k-1) = 2^(k-3)*4 := by
    rw [show k-1=k-3+2 by omega,Nat.pow_add]
  have c := Nat.pow_succ 2 (k-1)
  rw [show (k-1).succ=k by omega] at c
  unfold dueAt
  omega

/-- Offset d of one walker can serve at most one of the named requests. -/
theorem separate (h : Calibrated s) (g : UnitSpeed w) (d : Int)
    (u : 2≤j) (l : j<k) (v : k<i)
    (x : w (dueAt i j)+d=s.tap j) (y : w (dueAt i k)+d=s.tap k) : False := by
  have a := back g (Nat.le_of_lt (reverse u l v))
  have b := h.rays.earlier l
  omega

def assign (s : Board) (i : Nat) (w : Nat → Int) (d : Int) :=
  Odometer.first (fun j => decide (w (dueAt i (j+2))+d=s.tap (j+2))) (i-2)

theorem assigned (h : Calibrated s) (g : UnitSpeed w) (d : Int) (u : j<i-2)
    (x : w (dueAt i (j+2))+d=s.tap (j+2)) : assign s i w d=j := by
  let y : Tape := fun k => decide (w (dueAt i (k+2))+d=s.tap (k+2))
  obtain ⟨_,f,z⟩ := Odometer.first_spec y (i-2)
  let k := Odometer.first y (i-2)
  have e : k≤j := by
    by_cases t : j<k
    · have p := f _ t
      simp [y,x,Odometer.blank] at p
    omega
  by_cases t : k<j
  · have p : y k=true := by
      cases q : y k with
      | true => rfl
      | false => have : k=i-2 := z q;omega
    exact False.elim (separate h g d (j:=k+2) (by omega) (by omega) (by omega)
      (of_decide_eq_true p) x)
  change k=j
  omega

def Covers (s : Board) (r : Tape) (a i R : Nat) (walk : Fin n → Nat → Int) :=
  ∀ j, 2≤j → j<i → ∀ t, t<2^i →
    requests (physical s (a+i)) r (fun _ => true) j t=true →
    ∃ q : Fin n, ∃ d : Fin (2*R+1), walk q t + (↑d.val-↑R)=s.tap j

private theorem count {k : Nat} (f : Fin n → Fin k → Nat) :
    (List.ofFn (fun j => List.ofFn (f j))).flatten.length=n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn,
      ih (fun j => f j.succ),Nat.succ_mul,Nat.add_comm]

/-- For this direct request protocol, a fixed fleet of physical walkers
of bounded radius cannot serve all widths. No claim about other protocols. -/
theorem lower (h : Calibrated s) (g : Locked s r i a) (walk : Fin n → Nat → Int)
    (speed : ∀ q, UnitSpeed (walk q)) (cover : Covers s r a i R walk) :
    i-2≤n*(2*R+1) := by
  let f := fun (q : Fin n) (d : Fin (2*R+1)) => assign s i (walk q) (↑d.val-↑R)
  rw [←count f]
  apply cover_size
  intro j l
  obtain ⟨e,x⟩ := demand h g (show j+2<i by omega)
  obtain ⟨q,d,y⟩ := cover (j+2) (by omega) (by omega) _ e x
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨q,rfl⟩,
    List.mem_ofFn.mpr ⟨d,assigned h (speed q) _ l y⟩⟩

end Rule30.Two.Six.Valve.Mux.Walk
