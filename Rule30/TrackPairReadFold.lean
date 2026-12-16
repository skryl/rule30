import Rule30.TrackPairReadMatrix

/-! Two remainders collapse the selected matrix. First substitute one
for the row radix. Then substitute eight for the column radix. -/
namespace Rule30.TrackPairRead.Wide
set_option Elab.async false
set_option maxHeartbeats 2500000

def folded (r : Nat) (f g : Nat → Nat) :=
  total (fun i => r^(total f i)*g i)

def compact (s n sizes chunks : Nat) :=
  let b := 2^(s+1)
  let r := b^n
  matrix s n (exclusive r n sizes) chunks%(r-1)%(b-8)

variable {r s n c : Nat} {f g : Nat → Nat}

theorem foldStep (r : Nat) (f g : Nat → Nat) (n : Nat) :
    folded r f g (n+1)=folded r f g n+r^(total f n)*g n :=
  totalStep ..

theorem foldFit (h : ∀i,i<n → c*g i+1≤r^(f i)) :
    c*folded r f g n+1≤r^(total f n) := by
  induction n with
  | zero => simp [folded]
  | succ n ih =>
    have u := ih fun i v => h i (by omega)
    have v := Nat.mul_le_mul_left (r^(total f n)) (h n (by omega))
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ c] at v
    rw [foldStep,Nat.mul_add,totalStep,Nat.pow_add]
    omega

theorem foldLow (h : ∀i,i<n → g i<8^(f i)) :
    folded 8 f g n<8^(total f n) := by
  have a := foldFit (r:=8) (c:=1) (n:=n) (g:=g) (f:=f) (fun i l => by rw [Nat.one_mul];exact h i l)
  omega

theorem foldRoom (u : 0<n) (d : 16≤r) (l : total f n≤n)
    (h : ∀i,i<n → g i<8^(f i)) : folded r f g n<r^n-1 := by
  have a : ∀i,i<n → 2*g i+1≤r^(f i) := by
    intro i e
    have z := h i e
    cases j : f i with
    | zero => rw [j,Nat.pow_zero] at z;rw [Nat.pow_zero];omega
    | succ k =>
      rw [j,Nat.pow_succ] at z
      have v := Nat.pow_le_pow_left (Nat.le_trans (by decide : 8≤16) d) k
      have b := Nat.mul_le_mul v d
      rw [Nat.pow_succ]
      omega
  have b := Nat.le_trans (foldFit a) (Nat.pow_le_pow_right (by omega : 0<r) l)
  have k := Nat.pow_le_pow_right (by omega : 0<r) (show 1≤n from u)
  rw [Nat.pow_one] at k
  omega

theorem equalPowers {m : Nat} (e : r%m=s%m) (k : Nat) : r^k%m=s^k%m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod,Nat.mul_mod (s^_),e,ih]

theorem reduce (r s : Nat) (f g : Nat → Nat) (n m : Nat) (e : r%m=s%m) :
    folded r f g n%m=folded s f g n%m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldStep,foldStep,Nat.add_mod,Nat.add_mod (folded s f g n),ih,
      Nat.mul_mod,Nat.mul_mod (s^_),equalPowers e]

theorem foldEight (r : Nat) (u : 8≤r) (l : 8^n≤r-8) (d : total f n≤n)
    (h : ∀i,i<n → g i<8^(f i)) : folded r f g n%(r-8)=folded 8 f g n := by
  have z : r%(r-8)=8%(r-8) := by
    generalize t : r-8=k
    have a : 8+k=r := by omega
    rw [←a,Nat.add_mod_right]
  have a := Nat.lt_of_lt_of_le (foldLow h)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<8) d) l)
  rw [reduce r 8 f g n _ z,Nat.mod_eq_of_lt a]

theorem alignChunk (l : total f n≤n) (h : ∀i,i<n → g i<8^(f i))
    (i : Nat) (e : i<n) : payload r n (total f i) (g i)=r^(total f i)*g i := by
  by_cases a : total f i<n
  · rw [payload,if_pos a]
  have v := Nat.le_trans (totalUp f (show i+1≤n from e)) l
  rw [totalStep] at v
  have b := h i e
  rw [show f i=0 by omega,Nat.pow_zero] at b
  simp [payload,a,show g i=0 by omega]

theorem output (u : 0<n) (d : 16≤2^(s+1)) (t : n<2^s) (k : 8^n≤2^(s+1)-8)
    (l : total f n≤n) (h : ∀i,i<n → g i<8^(f i)) :
    let r := (2^(s+1))^n
    compact s n (poly r f n) (poly r g n)=folded 8 f g n := by
  have p : total f n<(2^(s+1))^n := by
    have j := Nat.pow_le_pow_right (Nat.two_pow_pos (s+1)) (show 1≤n from u)
    rw [Nat.pow_one,Nat.pow_succ 2 s] at j
    exact Nat.lt_of_lt_of_le (by rw [Nat.pow_succ];omega : total f n<2^(s+1))
      (by rw [Nat.pow_succ];exact j)
  have a : small (2^s) (total f) n :=
    fun i e => Nat.lt_of_le_of_lt (totalUp f (Nat.le_of_lt e)) (by omega)
  have b : small (2^(s+1)) g n := by
    intro i e
    have v := Nat.le_trans (totalUp f (show i+1≤n from e)) l
    rw [totalStep] at v
    exact Nat.lt_of_lt_of_le (h i e) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0<8) (by omega : f i≤n)) (by omega))
  have v := wide s u
  have q := foldRoom u d l h
  simp only [compact]
  rw [prior v p,selected t u a b,substitute (by omega : 1≤(2^(s+1))^n)]
  · rw [same (alignChunk l h)]
    exact foldEight _ (by omega) k l h
  rw [same (alignChunk l h)]
  exact q

end Rule30.TrackPairRead.Wide
