import Rule30.TrackBeaconWord

/-! Select the six common polarities once per address. They depend
only on the clock and the address, never on the payload or the tape. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def level (n : Nat) := if n≤4 then 3*n+1 else 14

def peek (q : Clock) (k n a : Nat) : Bool :=
  q.row (2^(3*k)*(a+marker n)) (q.tap (3*k+level n))

def basis (q : Clock) (k : Nat) : Nat → Nat
  | 0 => 16385
  | n+1 => basis q k n+2^level n*(peek q k n (basis q k n)).toNat

def bias (q : Clock) (k : Nat) := basis q k 6

variable (q : Clock) (k : Nat)

theorem level.pos (n : Nat) : 0<level n := by unfold level;split <;> omega

theorem level.incr {i j : Nat} (e : i<j) (g : j≤5) : level i<level j := by
  unfold level
  split <;> split <;> omega

theorem peek.more (n a b r : Nat) :
    peek q k n (a+2^r*b)=
      q.row (2^(3*k)*(a+marker n)+2^(3*k+r)*b) (q.tap (3*k+level n)) := by
  unfold peek
  rw [show a+2^r*b+marker n=a+marker n+2^r*b by omega,
    Nat.mul_add,Nat.pow_add,Nat.mul_assoc]

theorem chosen (i : Nat) : peek q k i (basis q k (i+1))=false := by
  rw [basis,peek.more,q.stride]
  change (peek q k i (basis q k i) ^^ _)=false
  cases peek q k i (basis q k i) <;> decide

theorem stays {i n : Nat} (e : i<n) (g : n≤5) :
    peek q k i (basis q k (n+1))=peek q k i (basis q k n) := by
  rw [basis,peek.more]
  exact q.periodic _ _ _ _ (q.decreasing (Nat.add_lt_add_left (level.incr e g) _))

theorem calibrated {i : Nat} (g : i≤5) : peek q k i (bias q k)=false := by
  suffices ∀j,i<j → j≤6 → peek q k i (basis q k j)=false from this 6 (by omega) (by decide)
  intro j e t
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : i=j
    · subst j;exact chosen q k i
    rw [stays q k (by omega) (by omega)]
    exact ih (by omega) (by omega)

theorem basis.odd (n : Nat) : basis q k n%2=1 := by
  induction n with
  | zero => rw [basis]
  | succ n ih =>
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (level.pos n)
    rw [basis,e,Nat.pow_add,show (2:Nat)^1=2 by rfl,Nat.mul_assoc,
      Nat.add_mul_mod_self_left,ih]

private def cost : Nat → Nat
  | 0 => 16385
  | n+1 => cost n+2^level n

theorem limits : 16385≤bias q k ∧ bias q k≤42131 := by
  have more (n : Nat) : 16385≤basis q k n ∧ basis q k n≤cost n := by
    induction n with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | succ n ih =>
      rw [basis,cost]
      have := Nat.two_pow_pos (level n)
      cases peek q k n (basis q k n) <;> simp only [Bool.toNat_true,Bool.toNat_false,
        Nat.mul_zero,Nat.mul_one] <;> omega
  exact more 6

def age (q : Clock) (k : Nat) (P w : Word) := 2^(3*k)*(bias q k+code P w)

def pin (q : Clock) (k i : Nat) := q.tap (3*(k+i)+1)

def wire (q : Clock) (k : Nat) := q.tap (3*k+14)

theorem pick {i : Nat} (g : i≤5) {b : Bool} {P w : Word}
    (h : ∃a,code P w=marker i+2^level i*(b.toNat+2*a)) :
    q.row (age q k P w) (q.tap (3*k+level i))=b := by
  obtain ⟨a,h⟩ := h
  rw [age,h,←Nat.add_assoc,Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,q.stride]
  change (peek q k i (bias q k) ^^ _)=b
  rw [calibrated q k g]
  cases b <;> simp [Bool.toNat] <;> omega

theorem presence (P w : Word) {i : Nat} (hi : i≤4) (hw : i≤w.length) :
    q.row (age q k P w) (pin q k i)=decide (i<w.length) := by
  unfold pin
  rw [show 3*(k+i)+1=3*k+level i by unfold level;rw [if_pos hi];omega]
  apply pick q k (by omega : i≤5)
  rw [level,if_pos hi]
  exact atMarker P w i hi hw

theorem datum (P w : Word) (e : 5≤w.length) :
    q.row (age q k P w) (wire q k)=tip w :=
  pick q k (by decide : 5≤5) (atData P w e)

end Rule30.TrackBeacon
