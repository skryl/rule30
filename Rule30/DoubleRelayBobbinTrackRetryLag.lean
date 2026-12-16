import Rule30.DoubleRelayBobbinTrackRetryCursor

/-! The execution windows start after the unbounded survey. As the
address rises, each old period is only one eighth of a new period.
Round up the remaining lag accordingly. With no further misses the
lag shrinks to at most one period after logarithmically many commands. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def resume (q : Queue.Panel) (last : Nat) := last/(q.P*8)+1

def delay (s : Plan) (initial : Nat) : Nat → Nat
  | 0 => initial+s.missed 0
  | n+1 => (delay s initial n+7)/8+s.missed (n+1)

theorem resumed (s : Plan) (q : Queue.Panel) (last : Nat) :
    last+q.P*8*s.missed 0<start q 0 0 (delay s (resume q last) 0) := by
  have hp : 0<q.P*8 := Nat.mul_pos (q.e.positive q.i) (by decide)
  have e := Nat.div_add_mod last (q.P*8)
  have l := Nat.mod_lt last hp
  rw [start,Nat.pow_zero,Nat.zero_add,Nat.zero_add,show (2:Nat)^3=8 by rfl,
    delay,resume,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_add,Nat.mul_succ (q.P*8)]
  omega

theorem ordered (s : Plan) (q : Queue.Panel) (initial n t u : Nat) (g : t≤u) :
    finish q (3*n) t (delay s initial n)+q.P*(2^(3*(n+1)+3)*s.missed (n+1)) <
      start q (3*(n+1)) u (delay s initial (n+1)) := by
  let r := delay s initial n
  have b : r≤8*((r+7)/8) := by omega
  have c : 2^(3*n+3)*r≤2^(3*n+3+3)*((r+7)/8) := by
    rw [Nat.pow_add _ (3*n+3),show (2:Nat)^3=8 by rfl,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b
  have e : 2^(3*n)*3<2^(3*n+3) := by
    rw [Nat.pow_add,show (2:Nat)^3=8 by rfl]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _)
  rw [finish,start,Nat.mul_succ 3 n,delay,Nat.mul_add (2^(3*n+3+3)),
    ←Nat.add_assoc (2^(3*n+3)),Nat.mul_add q.P (_+_),←Nat.add_assoc u]
  exact Nat.add_lt_add_right
    (Nat.add_lt_add_of_le_of_lt g
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_lt_of_le e c) (q.e.positive q.i))) _

theorem decays (s : Plan) (initial a : Nat) (g : ∀i,s.missed (a+i+1)=0) (k : Nat) :
    delay s initial (a+k) ≤ delay s initial a/8^k+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,delay,g,Nat.pow_succ,←Nat.div_div_eq_div_mul]
    omega

theorem caught_up (s : Plan) (initial a : Nat) (g : ∀i,s.missed (a+i+1)=0) (k : Nat)
    (h : delay s initial a<8^k) : delay s initial (a+k)≤1 := by
  have z := decays s initial a g k
  rwa [Nat.div_eq_of_lt h] at z

end Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
