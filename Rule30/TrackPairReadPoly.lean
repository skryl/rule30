import Rule30.TrackPairReadSerial

/-! A packed polynomial is an auxiliary specification of the clock
arithmetic. The integer operations themselves do not iterate over
the word. -/
namespace Rule30.TrackPairRead.Wide
set_option Elab.async false
set_option maxHeartbeats 1800000

def poly (r : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0+r*poly r (fun i => f (i+1)) n

def small (r : Nat) (f : Nat → Nat) (n : Nat) := ∀i,i<n → f i<r

def rep (r n : Nat) := (r^n-1)/(r-1)

variable {r s n : Nat} {f g : Nat → Nat}

theorem back (r : Nat) (f : Nat → Nat) (n : Nat) :
    poly r f (n+1)=poly r f n+r^n*f n := by
  induction n generalizing f with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,ih,Nat.mul_add,poly,Nat.pow_succ',Nat.mul_assoc r (r^n),Nat.add_assoc]

theorem same (h : ∀i,i<n → f i=g i) : poly r f n=poly r g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [back,back,ih (fun i u => h i (by omega)),h _ (by omega)]

theorem mono (h : ∀i,i<n → f i≤g i) : poly r f n≤poly r g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [back,back]
    exact Nat.add_le_add (ih fun i u => h i (by omega)) (Nat.mul_le_mul_left _ (h n (by omega)))

theorem empty (r n : Nat) : poly r (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [back,ih]

theorem factor (c r : Nat) (f : Nat → Nat) (n : Nat) :
    c*poly r f n=poly r (fun i => c*f i) n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [back,back,Nat.mul_add,ih,Nat.mul_left_comm c (r^n)]

theorem plus (r : Nat) (f g : Nat → Nat) (n : Nat) :
    poly r f n+poly r g n=poly r (fun i => f i+g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [back,back,back,Nat.mul_add,←ih]
    omega

theorem minus (h : ∀i,i<n → g i≤f i) :
    poly r f n-poly r g n=poly r (fun i => f i-g i) n := by
  have u : poly r (fun i => f i-g i) n+poly r g n=poly r f n := by
    rw [plus]
    exact same (fun i l => Nat.sub_add_cancel (h i l))
  omega

theorem fits (h : small r f n) : poly r f n<r^n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [back,Nat.pow_succ]
    have l := ih fun i u => h i (by omega)
    have v := Nat.mul_le_mul_left (r^n) (show f n+1≤r from h n (by omega))
    rw [Nat.mul_succ] at v
    omega

theorem atLast (h : small r f (n+1)) :
    poly r f (n+1)/r^n=f n := by
  have a := fits (n:=n) (r:=r) (f:=f) (fun i u => h i (by omega))
  rw [back,Nat.add_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt a,Nat.add_zero]

theorem low (h : small r f n) : poly r f (n+1)%r^n=poly r f n := by
  rw [back,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fits h)]

theorem series (u : 1<r) (n : Nat) :
    rep r n=poly r (fun _ => 1) n := by
  have l : 1+(r-1)*poly r (fun _ => 1) n=r^n := by
    induction n with
    | zero => simp [poly]
    | succ n ih =>
      rw [back,Nat.mul_one,Nat.mul_add,←Nat.add_assoc,ih,Nat.pow_succ',
        Nat.sub_mul,Nat.one_mul]
      have v := Nat.le_mul_of_pos_left (r^n) (by omega : 0<r)
      omega
  rw [rep,←l,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem constant (u : 1<r) (n c : Nat) :
    c*rep r n=poly r (fun _ => c) n := by rw [series u,factor];simp

theorem replace (r s : Nat) (f : Nat → Nat) (n m : Nat) (h : r%m=s%m) :
    poly r f n%m=poly s f n%m := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [poly,poly,Nat.add_mod,Nat.add_mod _ (s*_),Nat.mul_mod,Nat.mul_mod s,h,ih]

theorem substitute (l : s≤r) (u : poly s f n<r-s) :
    poly r f n%(r-s)=poly s f n := by
  have z : r%(r-s)=s%(r-s) := by
    generalize d : r-s=m
    have a : s+m=r := by omega
    rw [←a,Nat.add_mod_right]
  rw [replace r s f n _ z,Nat.mod_eq_of_lt u]

end Rule30.TrackPairRead.Wide
