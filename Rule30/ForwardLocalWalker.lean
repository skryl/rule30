import Rule30.ForwardLocalTime

/-!
Velocity is measured in 128ths of a site per ordinary tick. The
remainder is finite control and the quotient is one walker. A
return leg tests only coincidence with the fixed origin, including
the finite remainder. All other legs are driven by the rear pair.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk)

theorem speed (x v : Int) (l : -128≤v) (u : v≤128) :
    -1≤(x+v)/128-x/128 ∧ (x+v)/128-x/128≤1 ∧
    0≤(x+v)%128 ∧ (x+v)%128<128 := by omega

theorem origin (x : Int) : x=0 ↔ x/128=0 ∧ x%128=0 := by omega

inductive Steps (v : Int) : Int → Nat → Int → Prop
  | stop {x} : Steps v x 0 x
  | tick {x t y} : Steps v (x+v) t y → Steps v x (t+1) y

inductive Home (v : Int) : Nat → Int → Nat → Prop
  | stop {t} : Home v t 0 t
  | tick {t x u} : x≠0 → Home v (t+1) (x+v) u → Home v t x u

variable {v x y z : Int} {t u r : Nat} {a b : Desk} {d i : Nat}

theorem steps (v x : Int) (t : Nat) : Steps v x t (x+v*t) := by
  induction t generalizing x with
  | zero => rw [Int.ofNat_zero,Int.mul_zero,Int.add_zero];exact .stop
  | succ n ih =>
    rw [Int.ofNat_succ,Int.mul_add,Int.mul_one,←Int.add_assoc,Int.add_right_comm]
    exact .tick (ih _)

theorem Steps.exact (h : Steps v x t y) : y=x+v*t := by
  induction h with
  | stop => simp
  | tick _ ih =>
    rw [ih,Int.ofNat_succ,Int.mul_add,Int.mul_one,Int.add_right_comm]
    omega

theorem Home.unique (h : Home v t x u) (g : Home v t x r) : u=r := by
  induction h generalizing r with
  | stop =>
    cases g with
    | stop => rfl
    | tick k _ => exact False.elim (k rfl)
  | tick h _ ih =>
    cases g with
    | stop => exact False.elim (h rfl)
    | tick _ g => exact ih g

theorem returnTo (e : v=16 ∨ v=43) (r : t≤u)
    (f : x+v*((u:Int)-t)=0) : Home v t x u := by
  induction m : u-t generalizing t x with
  | zero =>
    have k : u=t := by omega
    subst u
    simp at f
    subst x
    exact .stop
  | succ m ih =>
    apply Home.tick
    · rcases e with rfl|rfl <;> omega
    exact ih (by omega) (by rcases e with rfl|rfl <;> omega) (by omega)

/-- Run the first velocity on each left move and the second on
each right move, one ordinary tick at a time. -/
def ride (d : Nat) (v : Int) (w : Nat) (a b : Desk) (x y : Int) :=
  ∃ z, Steps v x (b.lag-a.lag) z ∧
    Steps (v-w) z (budget d (b.time-a.time)) y

def charge (d w : Nat) (a b : Desk) := w*budget d (b.time-a.time)

theorem fare (f : probe d a b i) (v x y : Int) (w : Nat) :
    ride d v w a b x y ↔
    y=x+v*((now d b:Int)-now d a)-charge d w a b := by
  obtain ⟨_,_,u⟩ := travel f
  have r : (now d b:Int)-now d a=↑(b.lag-a.lag)+↑(budget d (b.time-a.time)) := by omega
  rw [r,Int.mul_add,charge,Int.natCast_mul]
  constructor
  · rintro ⟨z,h,g⟩
    rw [g.exact,h.exact,Int.sub_mul];omega
  intro e
  refine ⟨_,steps _ _ _,?_⟩
  have k := steps (v-w) (x+v*↑(b.lag-a.lag)) (budget d (b.time-a.time))
  rw [Int.sub_mul] at k
  rw [show y=x+v*↑(b.lag-a.lag)+(v*↑(budget d (b.time-a.time))-↑w*↑(budget d (b.time-a.time))) by omega]
  exact k

end Rule30.ForwardLocal
