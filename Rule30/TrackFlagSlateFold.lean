import Rule30.TrackFlagSlateFrame

/-! Streaming the packet sequence in order gives exactly the
row checker. The first packet clears any earlier core state. -/
namespace Rule30.TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {n m : Nat}

theorem byColumn (m x y : Nat) (f : Nat → State p)
    (g : ∀i,i<m → f (i+1)=take (f i) (x/8^i%8) (y/8^i%8)) :
    f m=scan m (f 0) x y := by
  induction m generalizing f x y with
  | zero => rfl
  | succ m ih =>
    have a := g 0 (by omega)
    rw [Nat.pow_zero,Nat.div_one,Nat.div_one] at a
    rw [scan,←a]
    refine ih (x/8) (y/8) (fun k => f (k+1)) ?_
    intro i h
    dsimp only
    rw [g (i+1) (by omega),Nat.pow_succ',Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]

theorem firstRow (x : Nat) (f : Nat → State p) (a : 0<n)
    (g : ∀i,i<n → f (i+1)=field n x i (f i)) :
    f n=row n (f 0) (x%radix n) (x/radix n%radix n) := by
  let z (i : Nat) := if i=0 then start (f i) (x%radix n%8) else f i
  have d := byColumn n (x%radix n/8) (x/radix n%radix n) z (by
    intro i h
    rw [show z (i+1)=f (i+1) by simp [z],g i h]
    simp only [field,header,lower,upper,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,
      Nat.pow_zero,Nat.div_one,z])
  rw [show z n=f n by simp [z,Nat.ne_of_gt a],show z 0=start (f 0) (x%radix n%8) by simp [z]] at d
  exact d

theorem nextRow (x i : Nat) (s : State p) (a : 0<n) :
    field n x (i+n) s=field n (x/radix n) i s := by
  simp only [field,header,lower,upper,Nat.add_mod_right,Nat.add_div_right _ a,
    Nat.pow_succ',←Nat.div_div_eq_div_mul]

theorem byRow (x : Nat) (f : Nat → State p) (a : 0<n)
    (g : ∀i,i<m*n → f (i+1)=field n x i (f i)) :
    f (m*n)=rolls m n (f 0) x := by
  induction m generalizing x f with
  | zero => rw [Nat.zero_mul];rfl
  | succ m ih =>
    rw [Nat.succ_mul] at g ⊢
    have d := firstRow x f a fun i h => g i (by omega)
    rw [rolls,←d]
    have z := ih (x/radix n) (fun j => f (j+n)) (by
      intro i h
      dsimp only
      rw [show i+1+n=i+n+1 by omega,g (i+n) (by omega),nextRow _ _ _ a])
    simpa only [Nat.zero_add] using z

theorem parsed (x : Nat) (f : Nat → State p) (a : 0<n)
    (g : ∀i,i<n*n → f (i+1)=unpack (f i) (packet n x i)) :
    f (n*n)=rolls n n (init p) x := by
  let z (i : Nat) := if i=0 then init p else f i
  have d := byRow (m:=n) x z a (by
    intro i l
    rw [show z (i+1)=f (i+1) by simp [z],g i l,(fields ..).1])
  rw [show z (n*n)=f (n*n) by simp [z,Nat.ne_of_gt (Nat.mul_pos a a)],show z 0=init p by simp [z]] at d
  exact d

end Rule30.TrackFlag.Slate
