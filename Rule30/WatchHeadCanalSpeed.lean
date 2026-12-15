import Rule30.WatchHeadCanalEastResult

/-!
A lag bound of floor(a*t/b) plus a placement allowance is fatal
whenever the current tape's launch multiplier B has (b-a)B > 4b.
This covers every rational slope below 3/7 on all marked launches,
and increasingly long return times for longer live tapes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
open Fast (Clock)
open Compass.Pulse (Word)

variable {a b t k u R E M B P : Nat}

theorem elapsed (h : t≤R+a*t/b+4*M) : (b-a)*t≤b*R+4*b*M := by
  have z := Nat.mul_le_mul_left b h
  have x : b*(a*t/b)≤a*t := by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  rw [Nat.mul_add,Nat.mul_add,boundEq] at z
  rw [Nat.sub_mul];omega
where
  boundEq : b*(4*M)=4*b*M := by rw [←Nat.mul_assoc,Nat.mul_comm b]

theorem estimate (p : 0<P) (y : t+P*E=P*M*B)
    (g : 4*b<(b-a)*B) (h : t≤R+a*t/b+4*(P*M)) :
    M≤b*R+(b-a)*E := by
  have f := elapsed h
  have v := Nat.mul_le_mul_right (P*M) g
  rw [Nat.succ_mul, Nat.mul_assoc (b-a), Nat.mul_comm B,←y,Nat.mul_add] at v
  have w := Nat.le_mul_of_pos_left (b*R) p
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_add,Nat.mul_left_comm P (b-a)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
