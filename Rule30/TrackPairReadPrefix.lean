import Rule30.TrackPairReadLanes

/-! One product with a geometric sum gives every prefix length.
No carry may leave a digit of the retained low portion. -/
namespace Rule30.TrackPairRead.Wide
set_option Elab.async false
set_option maxHeartbeats 1800000

def total (f : Nat → Nat) := poly 1 f
def partials (f : Nat → Nat) (i : Nat) := total f (i+1)
def inclusive (r n x : Nat) := x*rep r n%r^n
def exclusive (r n x : Nat) := inclusive r n x*r%r^n

variable {f : Nat → Nat} {r n i j : Nat}

@[simp] theorem totalZero (f : Nat → Nat) : total f 0=0 := rfl

theorem totalStep (f : Nat → Nat) (n : Nat) :
    total f (n+1)=total f n+f n := by simp [total,back]

theorem totalHead (f : Nat → Nat) (n : Nat) :
    total f (n+1)=f 0+total (fun i => f (i+1)) n := by
  unfold total
  rw [poly,Nat.one_mul]

theorem totalUp (f : Nat → Nat) (l : i≤j) : total f i≤total f j := by
  induction j with
  | zero => exact Nat.le_of_eq (congrArg (total f) (by omega))
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    rw [totalStep]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem totalBound (f : Nat → Nat) (n a : Nat) (l : ∀i,i<n → f i≤a) :
    total f n≤n*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [totalStep,Nat.succ_mul]
    exact Nat.add_le_add (ih fun i h => l i (by omega)) (l n (by omega))

theorem telescope (h : 1<r) (f : Nat → Nat) (n : Nat) :
    (r-1)*poly r (partials f) n+poly r f n=r^n*total f n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have v : (r-1)*(r^n*partials f n)+r^n*f n+r^n*total f n=r^(n+1)*total f (n+1) := by
      rw [partials,Nat.pow_succ',Nat.mul_assoc r,Nat.add_assoc,←Nat.mul_add,Nat.add_comm (f n),
        ←totalStep,←Nat.succ_mul,show (r-1).succ=r by omega]
    rw [back,back,Nat.mul_add]
    omega

theorem geometric (u : 1<r) (n : Nat) : 1+(r-1)*rep r n=r^n := by
  rw [series u]
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [back,Nat.mul_one,Nat.mul_add,←Nat.add_assoc,ih,Nat.pow_succ',Nat.sub_mul,Nat.one_mul]
    have v := Nat.le_mul_of_pos_left (r^n) (by omega : 0<r)
    omega

theorem cumulative (u : 1<r) (l : total f n<r) :
    inclusive r n (poly r f n)=poly r (partials f) n := by
  let p := poly r (partials f) n
  let k := rep r n
  have a : small r (partials f) n :=
    fun i h => Nat.lt_of_le_of_lt (totalUp f (show i+1≤n from h)) l
  have b : p≤total f n*k := by
    unfold k
    rw [constant u]
    exact mono (fun i h => totalUp f (show i+1≤n from h))
  have c : (r-1)*p+poly r f n=r^n*total f n := telescope u f n
  have d : 1+(r-1)*k=r^n := geometric u n
  have e := congrArg (fun x => x*k) c
  dsimp only at e
  rw [Nat.add_mul,Nat.mul_assoc (r^n),Nat.mul_right_comm (r-1) p k,
    show (r-1)*k=r^n-1 by omega,Nat.sub_mul,Nat.one_mul] at e
  have z := Nat.le_mul_of_pos_left p (Nat.pow_pos (by omega : 0<r) (n:=n))
  have g := Nat.mul_le_mul_left (r^n) b
  have v : poly r f n*k=p+r^n*(total f n*k-p) := by rw [Nat.mul_sub];omega
  change poly r f n*k%r^n=p
  rw [v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show p<r^n from fits a)]

theorem prior (u : 1<r) (l : total f n<r) :
    exclusive r n (poly r f n)=poly r (total f) n := by
  rw [exclusive,cumulative u l]
  cases n with
  | zero => simp [poly]
  | succ n =>
    have a : small r (partials f) n :=
      fun i h => Nat.lt_of_le_of_lt (totalUp f (show i+1≤n+1 by omega)) l
    rw [Nat.mul_comm,Nat.pow_succ',Nat.mul_mod_mul_left,low a]
    rw [poly,totalZero,Nat.zero_add]
    rfl

end Rule30.TrackPairRead.Wide
