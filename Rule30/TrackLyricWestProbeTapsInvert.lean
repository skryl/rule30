import Rule30.TrackLyricWestProbeTapsArm

/-! Read H from a physical pulse at 3H. A three-state carry
recovers the next output bit from each tap, least significant
first. The entire word is never held at the origin. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

def decode (q : Fin 3) (z : Bool) : Bool × Fin 3 :=
  let b := z != decide (q.val%2=1)
  (b,⟨(q.val+3*b.toNat)/2,by cases b <;> simp <;> omega⟩)
def residual (H i : Nat) : Fin 3 :=
  ⟨3*(H%2^i)/2^i,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide))⟩
def input (s i : Nat) := (array (s+site i) (site i)).digit
def register (s : Nat) : Nat → Fin 3
  | 0 => 0
  | i+1 => (decode (register s i) (input s i)).2
def field (s i : Nat) := (decode (register s i) (input s i)).1

variable {m H s i h r : Nat}

theorem balance (H i : Nat) :
    3*H/2^i=3*(H/2^i)+(residual H i).val := by
  have e := Nat.div_add_mod H (2^i)
  have h : 3*H=2^i*(3*(H/2^i))+3*(H%2^i) := by
    rw [Nat.mul_left_comm (2^i) 3];omega
  rw [h,Nat.mul_add_div (Nat.two_pow_pos _)]
  rfl

theorem recovered (H i : Nat) :
    decode (residual H i) ((3*H).testBit i)=(H.testBit i,residual H (i+1)) := by
  have a : ((3*H).testBit i != decide ((residual H i).val%2=1))=H.testBit i := by
    rw [Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,balance]
    apply Bool.eq_iff_iff.mpr
    by_cases h : (residual H i).val%2=1 <;> simp [h] <;> omega
  refine Prod.ext a ?_
  apply Fin.ext
  have g := balance H (i+1)
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,balance] at g
  dsimp only [decode]
  rw [a]
  rw [Nat.testBit_to_div_mod]
  by_cases h : H/2^i%2=1
  · rw [decide_eq_true h,Bool.toNat_true];omega
  rw [decide_eq_false h,Bool.toNat_false];omega

theorem saved (e : s=3*H) (l : 2^i≤s) :
    register s i=residual H i := by
  induction i with
  | zero =>
    apply Fin.ext
    simp [register,residual,Nat.mod_one]
  | succ i ih =>
    have k : 2^i≤s := by rw [Nat.pow_succ] at l;omega
    rw [register,ih k,input,exposed k]
    change (decode (residual H i) (s.testBit i)).2=_
    rw [e,recovered]

theorem raw (e : s=3*H) (l : 2^i≤s) : field s i=H.testBit i := by
  rw [field,saved e l,input,exposed l]
  change (decode (residual H i) (s.testBit i)).1=_
  rw [e,recovered]

theorem digit (e : s=3*H) (l : 2^m≤s)
    (a : H=2^m+(2^r*h+1)) (p : 1<2^r) (g : r≤i) (u : i<m) :
    field s i=h.testBit (i-r) := by
  have k := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt u)) l
  rw [raw e k,a,Nat.testBit_two_pow_add_gt u,Nat.testBit_two_pow_mul_add _ p,if_neg (by omega)]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
