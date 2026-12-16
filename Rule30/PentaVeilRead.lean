import Rule30.PentaVeilCost

/-! At a read the tap displays the logical bit. The same tap
displayed its mask in the earlier write. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
set_option Elab.async false

theorem at_phase (q : Panel) (m s i t a : Nat)
    (h : t+base m=2*8^i*a) :
    q.after (q.stream s) t (q.tap (rank i)) =
      (mask q m s i ^^ decide (a%2=1)) := by
  have off_eq : off m i+base m=period i*(base m/period i+1) := by
    have := Nat.mod_add_div (base m) (period i)
    have := Nat.mod_lt (base m) (large i)
    rw [off,Nat.mul_succ];omega
  have eq : s+t+2^(rank i)*(2*(base m/period i+1)) =
      s+off m i+2^(rank i)*a := by
    rw [scale,←Nat.mul_assoc (2*8^i),show 2*8^i*2=period i by unfold period;omega]
    omega
  have l := q.stride (s+t) (rank i) (2*(base m/period i+1))
  rw [eq,q.stride] at l
  simp only [Nat.mul_mod_right, Nat.zero_ne_one,decide_false,Bool.xor_false] at l
  rw [q.clock,mask]
  exact l.symm

theorem exactPhase (q : Panel) (m s i t : Nat)
    (h : period i ∣ t+base m) :
    q.after (q.stream s) t (q.tap (rank i))=mask q m s i := by
  obtain ⟨a,ha⟩ := h
  have g : t+base m=2*8^i*(2*a) := by
    rw [ha,←Nat.mul_assoc (2*8^i),show 2*8^i*2=period i by unfold period;omega]
  rw [at_phase q m s i t _ g];simp

theorem balance (m : Nat) (M : Key) (d : Bool) (w : List Bool)
    (h : 0<m → M 0=d) :
    ∃ a, paint m M (d::w)+base m+1=2*a ∧
      (M 0 ^^ decide (a%2=1))=d := by
  cases m with
  | zero =>
    by_cases g : d=M 0
    · refine ⟨4+4*paint 0 (tail M) w,?_,?_⟩
      · simp [paint,digit,g,base,R];omega
      · have e : (4+4*paint 0 (tail M) w)%2=0 := by omega
        simp [e,g]
    · refine ⟨3+4*paint 0 (tail M) w,?_,?_⟩
      · simp [paint,digit,g,base,R];omega
      · have e : (3+4*paint 0 (tail M) w)%2=1 := by omega
        simp [e,Bool.eq_not_of_ne g]
  | succ m =>
    refine ⟨4+4*paint m (tail M) w+16*R m,?_,?_⟩
    · simp [paint,digit,base,rep];omega
    · have e : (4+4*paint m (tail M) w+16*R m)%2=0 := by omega
      simp [e,h (by omega)]

theorem physical (q : Panel) (m s k : Nat) (d : Bool) (w : List Bool)
    (l : m≤k+(d::w).length) (h : k<m → mask q m s k=d) :
    head q (q.stream s) (face m k (mask q m s) (d::w))=d := by
  let M := mask q m s
  change head q (q.stream s) (face m k M (d::w))=_
  rw [head,readAt,(parse m k M _ l).1]
  obtain ⟨a,b,g⟩ := balance (m-k) (drop M k) d w (fun r => h (by omega))
  have c : face m k M (d::w)+8^k+base m=2*8^k*a := by
    rw [Nat.add_right_comm,phase,←Nat.mul_succ,Nat.succ_eq_add_one,b,Nat.mul_comm 2 (8^k),
      Nat.mul_assoc]
  rw [at_phase q _ _ _ _ _ c]
  exact g

theorem period_mono {i j : Nat} (h : i≤j) : period i ∣ period j :=
  Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 8 h)

theorem due_eq (m e L : Nat) (l : m≤e) (p : 0<L) :
    due m e L+base m=period (e+L-1) := by
  rw [due,Nat.sub_add_cancel]
  have a : 8^m≤8^(e+L-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have b := lengths m
  rw [base,period];omega

theorem measured (q : Panel) (m s e L j : Nat) (l : m≤e) (h : j<L) :
    keyAt q (q.stream s) m e L j=mask q m s (e+j) := by
  rw [keyAt]
  apply exactPhase
  rw [due_eq m e L l (by omega)]
  exact period_mono (by omega)

theorem encoded (q : Panel) (m s e : Nat) (v : List Bool) (l : m≤e) :
    paint 0 (keyAt q (q.stream s) m e v.length) v =
      paint 0 (drop (mask q m s) e) v :=
  agrees v (fun _ h => measured q _ _ _ _ _ l h)

end Rule30.Penta.Veil
