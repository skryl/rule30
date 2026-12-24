import Rule30.CouplerStripeAbacusResult

/-! The western launcher need only know the unary distance modulo
six. Independently, a pulse with phase zero or one can grow into any
requested register during a flight lasting a multiple of six ticks.
At most two extra whole counter cycles suffice for alignment. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def seedAge (a : Nat) := a%2
def lead (n a : Nat) := epoch n + a - seedAge a
def extra (n a : Nat) :=
  if lead n a%3=0 then 0 else
  if (lead n a+modulus n)%3=0 then 1 else 2
def charge (n a : Nat) := lead n a+modulus n*extra n a

private theorem powMod (k : Nat) : 2^k%3=1 ∨ 2^k%3=2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem charged (n a : Nat) :
    192≤charge n a ∧ charge n a%6=0 ∧ extra n a≤2 ∧
    seedAge a+charge n a=epoch n+a+modulus n*extra n a := by
  have p : modulus n%3=1 ∨ modulus n%3=2 := powMod _
  have q : modulus n%2=0 := by
    rw [modulus,width,Nat.pow_succ];omega
  have e : 192≤lead n a ∧ lead n a%2=0 ∧ seedAge a+lead n a=epoch n+a := by
    unfold lead epoch seedAge
    omega
  have u : modulus n%6=2 ∨ modulus n%6=4 := by omega
  have v : lead n a%6=0 ∨ lead n a%6=2 ∨ lead n a%6=4 := by omega
  unfold charge extra
  split
  · simp only [Nat.mul_zero];omega
  split
  · simp only [Nat.mul_one];omega
  rcases u with u|u <;> rcases v with v|v|v <;> omega

theorem prefixCycle (n s : Nat) (h : epoch n≤s) :
    Clock.Returns Counter.one (limit n) s (modulus n) := by
  have l := bounds n
  have u : Clock.Returns Counter.one (Counter.tap (n+2)) s (modulus n) := by
    rw [modulus,width,Nat.pow_succ,Nat.mul_two]
    exact (Counter.clock (n+2)).cycle.later
      (show Counter.start (width n)≤s by omega)
  rcases Nat.le_total 112 (Counter.tap (n+2)) with p|p
  · rw [limit,Nat.max_eq_right p]
    exact u
  rw [limit,Nat.max_eq_left p,modulus,width,Nat.pow_add,Nat.mul_comm (2^n)]
  exact (period.later (t:=s) (by unfold epoch at h;omega)).times _

theorem create (n a : Nat) (j : Int) (l : j≤limit n) :
    ray (ray Counter.one (seedAge a)) (charge n a) j=phase n a j := by
  rw [←Carrier.add,(charged n a).2.2.2]
  exact ((prefixCycle n (epoch n+a) (by omega)).times (extra n a)) _ l

end Rule30.WriteChain.Forge
