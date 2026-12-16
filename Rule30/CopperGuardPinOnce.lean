import Rule30.CopperGuardPinLow
import Rule30.CopperGuardPinHigh
/-! At most one Pin port on an entire Rule 30 orbit. This
continues to hold on finite strips until the western overlap is lost. -/
namespace Rule30.Copper.GuardPin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


variable {x : Row} {A B s u : Int} {t T U : Nat}

def limit (A : Int) (t : Nat) (a : Bool) : Int :=
  if a then A-19-↑((t-16)/2) else A-16

theorem later (h : Pin.Port x A) (l : 0<t) (v : s≤limit A t (x A)) :
    ¬Strip (run x t) s B := by
  cases a : x A
  · exact low h a l (by simpa [limit,a] using v)
  exact high h a l (by simpa [limit,a] using v)

theorem once (h : Pin.Port (run x T) A) (l : T<U) : ¬Pin.Port (run x U) B := by
  intro f
  have k := later (x:=run x T) (s:=min (B-9) (limit A (U-T) (run x T A)))
    (B:=B) h (t:=U-T) (by omega) (by omega)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt l)] at k
  exact k (full f (by omega))

theorem uniqueTime (h : Pin.Port (run x T) A) (g : Pin.Port (run x U) B) : T=U := by
  rcases Nat.lt_trichotomy T U with v|v|v
  · exact False.elim (once h v g)
  · exact v
  exact False.elim (once g v h)

def extend (x : Row) (A : Int) : Row := fun i =>
  if i<A-9 then bit (83+(i-(A-9))) else x i

theorem unchanged (g : Strip x s A) (j : Int) (l : s≤j) : extend x A j=x j := by
  rw [extend]
  split
  · rw [g.2 _ l (by omega),template,if_pos (by omega)]
  rfl

theorem restored (g : Strip x s A) : Pin.Port (extend x A) A := by
  constructor
  · intro i l
    rw [extend,if_pos l]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<9
  · rw [word_bit _ _ a,unchanged g _ (by have := g.1;omega),
      g.2 _ (by have := g.1;omega) (by omega),template,if_neg (by omega),
      show (A-9+↑i-(A-9)).toNat=i by omega]
  have b : 2^9≤2^i := Nat.pow_le_pow_right (by decide) (show 9≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ 9) b),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 246<2^9 by decide) b)]

/-- The two western strips cannot overlap across the protected boundary
while still shielded from unknown western data. -/
theorem finite (g : Strip x s A) (l : 0<t) (v : s+↑t≤B-9)
    (w : s+↑t≤limit A t (x A)) (z : u≤limit A t (x A)) :
    ¬Strip (run x t) u B := by
  intro r
  apply later (restored g) (B:=B) (s:=max (s+↑t) u) l
  · rw [unchanged g _ (by have := g.1;omega)]
    omega
  refine ⟨by have := r.1;omega,?_⟩
  intro i a b
  refine Eq.trans (light_cone ?_) (r.2 i (by omega) b)
  intro j e _
  exact unchanged g j (by omega)

end Rule30.Copper.GuardPin
