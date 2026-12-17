import Rule30.TrackQuorumDFAStream

/-! Backward propagation of all surviving runs for five waiting states.
Choose one descending edge at each state, with a given destination tree p.
Each of the 100,000 choices of descent symbols and free destinations gets
its own bit. The mask for a digit is a periodic series of intervals. -/
namespace Rule30.TrackQuorum.DFA.Five
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure V where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq

def V.atState (v : V) : Nat → Nat
  | 1 => v.a
  | 2 => v.b
  | 3 => v.c
  | 4 => v.d
  | 5 => v.e
  | _ => 0

def span := 100000
def fill := (1 <<< span) - 1

def repeatMask (w a : Nat) : Nat → Nat
  | 0 => a
  | n+1 =>
    let v := repeatMask w a n
    v ||| (v <<< (w*2^n))

def reps : Nat → Nat
  | 0 => 14
  | 1 => 10
  | 2 => 7
  | 3 => 4
  | _ => 0

def mask (k lo sz : Nat) :=
  let w := 10^k
  repeatMask (10*w) (((1 <<< (w*sz))-1) <<< (lo*w)) (reps k)

def gate (b k p : Nat) (v : V) : Nat :=
  (v.atState p &&& mask k (b*5) 5) |||
  (v.a &&& mask k ((1-b)*5) 1) |||
  (v.b &&& mask k ((1-b)*5+1) 1) |||
  (v.c &&& mask k ((1-b)*5+2) 1) |||
  (v.d &&& mask k ((1-b)*5+3) 1) |||
  (v.e &&& mask k ((1-b)*5+4) 1)

def roll (b : Nat) (p v : V) : V :=
  ⟨gate b 0 p.a v,gate b 1 p.b v,gate b 2 p.c v,gate b 3 p.d v,gate b 4 p.e v⟩

/-- Site zero, ticks 412 through 583, oldest bit at the high end. -/
def record : Nat := 0x4d470f77edc1910b58c5997139d5b20c6af0d29db54

def loop (p : V) : Nat → V
  | 0 => ⟨fill,fill,fill,fill,fill⟩
  | n+1 => roll ((record >>> n)%2) p (loop p n)

def check (p : V) (n : Nat) : Nat :=
  let v := loop p n
  v.a ||| v.b ||| v.c ||| v.d ||| v.e

def Label (i : Nat) := 1≤i ∧ i≤5

def digit (u i : Nat) := (u/10^(i-1))%10

/-- The designated edge is taken on the digit's high half and the
other destination is given by its residue modulo five. -/
def Edge (p : V) (u i b j : Nat) :=
  (digit u i/5=b ∧ p.atState i=j) ∨
  (digit u i/5=1-b ∧ digit u i%5+1=j)

theorem repeat_bit (w a n j : Nat) (h : a<2^w) :
    (repeatMask w a n).testBit j = (decide (j<w*2^n) && a.testBit (j%w)) := by
  induction n generalizing j with
  | zero =>
    rw [repeatMask]
    by_cases k : j<w
    · simp [k,Nat.mod_eq_of_lt k]
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : w≤j)))
    simp [k,z]
  | succ n ih =>
    rw [repeatMask,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,Nat.pow_succ,←Nat.mul_assoc]
    by_cases k : j<w*2^n
    · simp [k,show j<w*2^n*2 by omega,show ¬j ≥ w*2^n by omega]
    · rw [Nat.sub_mul_mod (Nat.le_of_not_gt k)]
      simp [k,show j ≥ w*2^n by omega,show j-w*2^n<w*2^n ↔ j<w*2^n*2 by omega]

theorem room (k : Nat) (l : k<5) : span≤10*10^k*2^(reps k) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem interval {k u lo sz : Nat} (l : k<5) (a : u<span) (r : lo+sz≤10)
    (b : lo≤u/10^k%10) (c : u/10^k%10<lo+sz) :
    (mask k lo sz).testBit u=true := by
  let w := 10^k
  have g : 0<w := Nat.pow_pos (by decide)
  have d : (((1 <<< (w*sz))-1) <<< (lo*w))<2^(10*w) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul]
    have f : 2^(w*sz)-1<2^(w*sz) := by have := Nat.two_pow_pos (w*sz);omega
    have e := Nat.mul_lt_mul_of_pos_right f (Nat.two_pow_pos (lo*w))
    rw [←Nat.pow_add] at e
    apply Nat.lt_of_lt_of_le e
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_comm w sz,Nat.add_comm,←Nat.add_mul]
    exact Nat.mul_le_mul_right w r
  have b' : lo≤u%(10*w)/w := by
    rw [Nat.mul_comm 10 w,Nat.mod_mul_right_div_self]
    exact b
  have c' : u%(10*w)/w<lo+sz := by
    rw [Nat.mul_comm 10 w,Nat.mod_mul_right_div_self]
    exact c
  have f := (Nat.le_div_iff_mul_le g).mp b'
  have e := (Nat.div_lt_iff_lt_mul g).mp c'
  rw [Nat.add_mul,Nat.mul_comm sz w] at e
  change (repeatMask (10*w) _ _).testBit u=true
  rw [repeat_bit _ _ _ _ d,decide_eq_true (Nat.lt_of_lt_of_le a (room k l)),Bool.true_and,
    Nat.testBit_shiftLeft,decide_eq_true f,Bool.true_and,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]

end Rule30.TrackQuorum.DFA.Five
