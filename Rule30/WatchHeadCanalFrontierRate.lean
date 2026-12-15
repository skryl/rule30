import Rule30.WatchHeadCanalFrontierMeet

/-! The new coefficient for a particular western wall. Only the
position of the moving Queue tap uses the transport theorem. The
return itself is allowed the full ordinary Rule 30 light cone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open East
open Fast (Clock)
open Compass.Pulse (Word)

variable {a b t R E M B P : Nat}

theorem elapsed (h : 21853*t≤21853*(R+a*t/b)+49980*M) :
    21853*(b-a)*t≤21853*b*R+49980*b*M := by
  have z := Nat.mul_le_mul_left b h
  have x := Nat.mul_le_mul_left 21853 (Nat.div_mul_le_self (a*t) b)
  rw [Nat.mul_comm (a*t/b)] at x
  rw [Nat.mul_left_comm b 21853 t,Nat.mul_add,Nat.mul_left_comm b 21853,
    Nat.mul_add,Nat.mul_add,Nat.mul_left_comm b 49980] at z
  rw [Nat.mul_assoc,Nat.sub_mul,Nat.mul_sub,Nat.mul_assoc 21853 b,Nat.mul_assoc 49980 b]
  omega

theorem estimate (p : 0<P) (y : t+P*E=P*M*B)
    (g : 49980*b<21853*(b-a)*B) (h : 21853*t≤21853*(R+a*t/b)+49980*(P*M)) :
    M≤21853*b*R+21853*(b-a)*E := by
  have f := elapsed h
  have v := Nat.mul_le_mul_right (P*M) g
  rw [Nat.succ_mul,Nat.mul_assoc (21853*(b-a)),Nat.mul_comm B,←y,Nat.mul_add] at v
  have w := Nat.le_mul_of_pos_left (21853*b*R) p
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_add,Nat.mul_left_comm P (21853*(b-a))]
  omega

variable {e : Encoding} {c : Clock} {w v : Word} {k u m d : Nat} {r : Int}
  {p : Plan.Target}

def Allowed (a b m : Nat) := 49980*b<21853*(b-a)*Speed.low m

def size (e : Encoding) (w : Word) (r : Int) (d a b : Nat) :=
  21853*b*(r+↑d+577-e.start w).toNat+21853*(b-a)*launch 0 w

theorem top (z : v.head?=some true) (l : m<v.length) (g : Allowed a b m) :
    49980*b<21853*(b-a)*(body v+1) := by
  cases v with
  | nil => contradiction
  | cons x t =>
    have q := Speed.minimum (v:=t) (m:=m) (Nat.le_of_succ_le_succ l)
    apply Nat.lt_of_lt_of_le g
    apply Nat.mul_le_mul_left
    rw [body,show x=true from Option.some.inj z,Speed.low]
    simp
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
