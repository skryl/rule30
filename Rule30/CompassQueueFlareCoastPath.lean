import Rule30.CompassQueueFlareCoastTime

/-! Quantitative consequences for a cold boundary. Its position
can be chosen from the actual history. There is no periodicity
hypothesis on the initial row or on the unobserved cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Fast (Clock)
open Pulse (Word)
open Ruler (frame)

def Holds (x : Row) (s : Nat → Int) (p : Int) (T : Nat) :=
  (∀ t<T,s (t+1)≤s t+1) ∧
  ∀ t≤T,Base (run x t) (s t) (p+39*↑t+s t)

theorem Holds.path {x : Row} {s : Nat → Int} {p : Int} {T : Nat}
    (h : Holds x s p T) {r : Int} (l : r+↑T≤s T) :
    Pair x r (p+r) 0 T := by
  intro t _ b
  have z : ∀ n, t≤n → n≤T → s n-↑n≤s t-↑t := by
    intro n
    induction n with
    | zero => intro e _;rw [show t=0 by omega];omega
    | succ n ih =>
      intro e g
      by_cases a : t=n+1
      · rw [a];omega
      have v := h.1 n (by omega)
      have w := ih (by omega) (by omega)
      omega
  have f := z T b (Nat.le_refl _)
  have q := h.2 t b
  constructor
  · rw [frame,q _ (by omega)]
    exact same (by omega)
  rw [frame,q _ (by omega)]
  exact same (by omega)

variable (c : Clock) {s : Nat → Int} {p : Int} {j n : Nat} {w : Word}

def gap (c : Clock) (s : Nat → Int) (j T : Nat) :=
  (c.tap (j+1)+↑T-s T+1).toNat

theorem boundary {T : Nat} (h : Holds c.x s p T) (j : Nat) :
    T<51*gap c s j T+c.P*2^(j+1)+15 := by
  let d := gap c s j T
  let r := c.tap (j+1)+1-↑d
  have g := h.path (r:=r) (by dsimp [r,d,gap];omega)
  have z := tap c (j+1) (d:=d) g (by dsimp [r];omega)
  rw [Nat.zero_add] at z
  exact z

theorem age (e : c.E+n=launch j (true::w)) {m : Nat}
    (l : m≤7+8*body w) :
    m*(c.P*2^(j+1))≤2*(c.P*n+c.P*c.E) := by
  rw [Nat.add_comm (c.P*n),←Nat.mul_add,e,formula,body,
    show (4+2*true.toNat+8*body w)+1=7+8*body w by simp [Bool.toNat];omega,
    Nat.pow_succ]
  calc
    _ = 2*(c.P*2^j)*m := by ac_rfl
    _ ≤ 2*(c.P*2^j)*(7+8*body w) := Nat.mul_le_mul_left _ l
    _ = _ := by ac_rfl

theorem length (e : c.E+n=launch j (true::w))
    (h : Holds c.x s p (c.P*n)) :
    5*(c.P*n)<357*gap c s j (c.P*n)+2*(c.P*c.E)+105 := by
  have a := age c e (m:=7) (by omega)
  have b := boundary c h j
  omega

theorem longer {b : Bool} (e : c.E+n=launch j (true::b::w))
    (h : Holds c.x s p (c.P*n)) :
    37*(c.P*n)<1989*gap c s j (c.P*n)+2*(c.P*c.E)+585 := by
  have a := age c e (m:=39) (by rw [body];omega)
  have z := boundary c h j
  omega

theorem reception (e : c.E+n=launch j (true::w))
    (h : Holds c.x s p (c.P*n)) {y : Row} {u : Nat} {i : Int}
    (l : i<s (c.P*n)+↑u)
    (f : ∀ a : Int,a≠c.tap (j+1)+↑(c.P*n) → run c.x (c.P*n) a=y a)
    (g : run (run c.x (c.P*n)) u i≠run y u i) :
    5*(c.P*n)<714*u+2*(c.P*c.E)+105 := by
  have z := length c e h
  have r : c.tap (j+1)+↑(c.P*n)≤i+↑u := by
    by_cases a : c.tap (j+1)+↑(c.P*n)≤i+↑u
    · exact a
    exact False.elim (g (light_cone fun k _ w => f k (by omega)))
  unfold gap at z
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
