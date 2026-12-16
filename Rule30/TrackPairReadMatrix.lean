import Rule30.TrackPairReadColumns

/-! Broadcast all offsets against all candidate output indices, compare
in parallel and select the corresponding packed chunks. -/
namespace Rule30.TrackPairRead.Wide
set_option Elab.async false
set_option maxHeartbeats 2700000

def indicators (s n y : Nat) :=
  let b := 2^(s+1)
  let rows := rep (b^n) n
  let cols := rep b n
  detect (2^s*cols*rows) (y*cols) (labels b n*rows) / 2^s

def matrix (s n y chunks : Nat) :=
  let b := 2^(s+1)
  chunks*rep b n &&& ((b-1)*indicators s n y)

variable {s n r : Nat} {f g : Nat → Nat}

theorem rightFactor (r : Nat) (f : Nat → Nat) (n c : Nat) :
    poly r f n*c=poly r (fun i => f i*c) n := by
  rw [Nat.mul_comm,factor]
  exact same fun _ _ => Nat.mul_comm ..

theorem xorEach (a : small ((2^(s+1))^n) f n) (b : small ((2^(s+1))^n) g n) :
    (poly ((2^(s+1))^n) f n ^^^ poly ((2^(s+1))^n) g n)=
      poly ((2^(s+1))^n) (fun i => f i ^^^ g i) n := by
  rw [←Nat.pow_mul] at *
  exact differ a b

theorem maskEach (a : small ((2^(s+1))^n) f n) (b : small ((2^(s+1))^n) g n) :
    (poly ((2^(s+1))^n) f n &&& poly ((2^(s+1))^n) g n)=
      poly ((2^(s+1))^n) (fun i => f i &&& g i) n := by
  rw [←Nat.pow_mul] at *
  exact mask a b

theorem belowHigh {p : Nat} (h : p<2^s) (l : n<2^s) :
    (p*rep (2^(s+1)) n ^^^ labels (2^(s+1)) n)≤2^s*rep (2^(s+1)) n := by
  have u := Nat.one_lt_two_pow (by omega : s+1≠0)
  have c : small (2^s) id n := fun i e => Nat.lt_trans e l
  have a : small (2^s) (fun _ => p) n := expand h
  rw [constant u,constant u,numbers (by rw [Nat.pow_succ];omega) u,differ a.next c.next]
  exact mono fun i e => Nat.le_of_lt (Nat.xor_lt_two_pow h (c i e))

theorem broad (u : 1<r) {x : Nat} (a : x<r) (n : Nat) : x*rep r n<r^n :=
  by rw [constant u];exact fits (expand a)

theorem eachKey {c : Nat} (a : small ((2^(s+1))^n) f n) (b : small ((2^(s+1))^n) g n)
    (l : c<(2^(s+1))^n) (v : ∀i,i<n → (f i ^^^ g i)≤c) :
    detect (poly ((2^(s+1))^n) (fun _ => c) n)
      (poly ((2^(s+1))^n) f n) (poly ((2^(s+1))^n) g n)=
    poly ((2^(s+1))^n) (fun i => detect c (f i) (g i)) n := by
  have d : small ((2^(s+1))^n) (fun i => c-(f i ^^^ g i)) n :=
    fun _ _ => Nat.lt_of_le_of_lt (Nat.sub_le ..) l
  rw [detect,xorEach a b,minus v,maskEach d (expand l)]
  rfl

theorem wide (s : Nat) (h : 0<n) : 1<(2^(s+1))^n := by
  rw [←Nat.pow_mul]
  exact Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) h))

theorem allKeys (l : n<2^s) (u : 0<n) (a : small (2^s) f n) :
    indicators s n (poly ((2^(s+1))^n) f n)=
    poly ((2^(s+1))^n) (fun i => poly (2^(s+1)) (flag (f i)) n) n := by
  have d := Nat.one_lt_two_pow (by omega : s+1≠0)
  have v := wide s u
  have j := broad d (show 2^s<2^(s+1) by rw [Nat.pow_succ];omega) n
  have t : labels (2^(s+1)) n<(2^(s+1))^n := by
    have g : n<2^(s+1) := by rw [Nat.pow_succ];omega
    rw [numbers g d]
    exact fits fun i e => Nat.lt_trans e g
  have h : small ((2^(s+1))^n) (fun i => f i*rep (2^(s+1)) n) n :=
    fun i e => broad d (a.next i e) n
  have k := eachKey h (expand t) j (fun i e => belowHigh (a i e) l)
  simp only [indicators]
  rw [constant v,constant v,rightFactor,k]
  have m : poly ((2^(s+1))^n)
      (fun i => detect (2^s*rep (2^(s+1)) n) (f i*rep (2^(s+1)) n) (labels (2^(s+1)) n)) n=
      2^s*poly ((2^(s+1))^n) (fun i => poly (2^(s+1)) (flag (f i)) n) n := by
    rw [factor]
    exact same fun i e => key l (a i e)
  rw [m,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem selected (l : n<2^s) (u : 0<n) (a : small (2^s) f n) (b : small (2^(s+1)) g n) :
    matrix s n (poly ((2^(s+1))^n) f n) (poly ((2^(s+1))^n) g n)=
    poly ((2^(s+1))^n) (fun i => payload (2^(s+1)) n (f i) (g i)) n := by
  have d := Nat.one_lt_two_pow (by omega : s+1≠0)
  have h : small ((2^(s+1))^n) (fun i => g i*rep (2^(s+1)) n) n :=
    fun i e => broad d (b i e) n
  have t : small ((2^(s+1))^n)
      (fun i => (2^(s+1)-1)*poly (2^(s+1)) (flag (f i)) n) n := by
    intro i _
    dsimp only
    rw [factor]
    exact fits (maskFine s n (f i))
  simp only [matrix]
  rw [rightFactor,allKeys l u a,factor,maskEach h t]
  exact same fun i e => take (b i e) n (f i)

end Rule30.TrackPairRead.Wide
