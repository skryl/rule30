import Rule30.TrackPairReadPoly

/-! Componentwise bit operations and a parallel equality test in
protected binary lanes. -/
namespace Rule30.TrackPairRead.Wide
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {r n s : Nat} {f g : Nat → Nat}

theorem front (h : f 0<r) :
    poly r f (n+1)%r=f 0 ∧ poly r f (n+1)/r=poly r (fun i => f (i+1)) n := by
  rw [poly,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_comm,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem combine (op : Nat → Nat → Nat) (e : op 0 0=0)
    (l : ∀x y,op x y%r=op (x%r) (y%r)) (u : ∀x y,op x y/r=op (x/r) (y/r))
    (a : small r f n) (b : small r g n) :
    op (poly r f n) (poly r g n)=poly r (fun i => op (f i) (g i)) n := by
  induction n generalizing f g with
  | zero => exact e
  | succ n ih =>
    have x := front (n:=n) (f:=f) (a 0 (by omega))
    have y := front (n:=n) (f:=g) (b 0 (by omega))
    have p := Nat.mod_add_div (op (poly r f (n+1)) (poly r g (n+1))) r
    rw [l,u,x.1,x.2,y.1,y.2,ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i h => a _ (by omega)) (fun i h => b _ (by omega))] at p
    exact p.symm

theorem mask (a : small (2^s) f n) (b : small (2^s) g n) :
    (poly (2^s) f n &&& poly (2^s) g n)=poly (2^s) (fun i => f i &&& g i) n :=
  combine (· &&& ·) rfl (fun _ _ => Nat.and_mod_two_pow) (fun _ _ => Nat.and_div_two_pow) a b

theorem differ (a : small (2^s) f n) (b : small (2^s) g n) :
    (poly (2^s) f n ^^^ poly (2^s) g n)=poly (2^s) (fun i => f i ^^^ g i) n :=
  combine (· ^^^ ·) rfl (fun _ _ => Nat.xor_mod_two_pow) (fun _ _ => Nat.xor_div_two_pow) a b

theorem small.next (a : small (2^s) f n) : small (2^(s+1)) f n :=
  fun i h => Nat.lt_of_lt_of_le (a i h) (Nat.pow_le_pow_right (by decide) (by omega))

theorem highDigit (x : Nat) (h : x<2^s) :
    (2^s-x &&& 2^s)=2^s*(if x=0 then 1 else 0) := by
  by_cases e : x=0
  · simp [e]
  rw [if_neg e,Nat.mul_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases v : i=s
  · subst i
    rw [Nat.testBit_lt_two_pow (by omega : 2^s-x<2^s)]
    simp
  simp [v,Ne.symm v]

def detect (hi x y : Nat) := (hi-(x ^^^ y)) &&& hi

theorem detectEq (a : small (2^s) f n) (b : small (2^s) g n) :
    detect (poly (2^(s+1)) (fun _ => 2^s) n)
      (poly (2^(s+1)) f n) (poly (2^(s+1)) g n)=
    2^s*poly (2^(s+1)) (fun i => if f i=g i then 1 else 0) n := by
  have u : small (2^s) (fun i => f i ^^^ g i) n :=
    fun i h => Nat.xor_lt_two_pow (a i h) (b i h)
  have c : small (2^(s+1)) (fun _ => 2^s) n := by
    intro i h
    have := Nat.two_pow_pos s
    dsimp only;rw [Nat.pow_succ];omega
  have d : small (2^(s+1)) (fun i => 2^s-(f i ^^^ g i)) n :=
    fun i h => Nat.lt_of_le_of_lt (Nat.sub_le ..) (c i h)
  have e : ∀i,i<n → (f i ^^^ g i)≤2^s := fun i h => Nat.le_of_lt (u i h)
  rw [detect,differ a.next b.next,minus e,mask d c,factor]
  apply same
  intro i h
  have z : (f i ^^^ g i)=0 ↔ f i=g i := by
    constructor
    · intro l
      have t := congrArg (fun x => f i ^^^ x) l
      simp [←Nat.xor_assoc] at t
      exact t.symm
    intro l;rw [l,Nat.xor_self]
  rw [highDigit _ (u i h)]
  simp only [z]

theorem oneColumn (h : small (2^s) f n) (j : Nat) :
    (poly (2^s) f n &&& poly (2^s) (fun i => (if i=j then 1 else 0)*(2^s-1)) n)=
    poly (2^s) (fun i => if i=j then f i else 0) n := by
  have l := Nat.two_pow_pos s
  have b : small (2^s) (fun i => (if i=j then 1 else 0)*(2^s-1)) n := by
    intro i _
    dsimp only;split <;> simp <;> omega
  rw [mask h b]
  apply same
  intro i a
  by_cases e : i=j
  · rw [if_pos e,Nat.one_mul,if_pos e,Nat.and_two_pow_sub_one_of_lt_two_pow (h i a)]
  simp [e]

end Rule30.TrackPairRead.Wide
