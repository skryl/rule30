import Rule30.TransitDriftPair

/-!
A rational-speed detector can have an arbitrary periodic movement
schedule. The restriction is strict speed less than one in absolute
value. Straight lines rounded down are included.
-/

namespace Rule30.Transit.Drift

structure Route (r : Nat → Int) (p : Nat) (d : Int) : Prop where
  steps : Walk r
  returns : ∀ t, r (t+p)=r t+d
  east : -(p:Int)<d
  west : d<p

def ray (b : Int) (p : Nat) (d : Int) (t : Nat) := (b+t*d)/(p:Int)

theorem line {p : Nat} {d : Int} (b : Int) (lo : -(p:Int)<d) (hi : d<p) :
    Route (ray b p d) p d := by
  have h : 0<(p:Int) := by omega
  have f (z : Int) : (z+p)/(p:Int)=z/p+1 := by
    rw [Int.add_ediv_of_dvd_right (Int.dvd_refl _),Int.ediv_self (by omega)]
  refine ⟨?_,?_,lo,hi⟩
  · intro t
    have l := Int.ediv_le_ediv h (show b+t*d≤b+(t+1:Nat)*d+p by
      rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul];omega)
    have u := Int.ediv_le_ediv h (show b+(t+1:Nat)*d≤b+t*d+p by
      rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul];omega)
    rw [f] at l u
    unfold ray;omega
  intro t
  unfold ray
  rw [Int.natCast_add,Int.add_mul,←Int.add_assoc,Int.add_mul_ediv_left _ _ (by omega)]

namespace Route
variable {r : Nat → Int} {p : Nat} {d : Int} (h : Route r p d)
include h

theorem positive : 0<p := by have := h.east;have := h.west;omega

theorem travel (t k : Nat) : r (t+k*p)=r t+k*d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,h.returns,ih,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_assoc]

theorem room (t k : Nat) :
    r (t+k*p)-↑(k*p:Nat)≤r t-k ∧ r t+k≤r (t+k*p)+↑(k*p:Nat) := by
  have l := Int.mul_le_mul_of_nonneg_left (show 1≤d+p by have := h.east;omega)
    (show (0:Int)≤k by omega)
  have u := Int.mul_le_mul_of_nonneg_left (show d+1≤(p:Int) by have := h.west;omega)
    (show (0:Int)≤k by omega)
  rw [Int.mul_one,Int.mul_add] at l
  rw [Int.mul_add,Int.mul_one] at u
  rw [h.travel,Int.natCast_mul]
  omega

theorem shift (z : Int) : Route (fun t => r t+z) p d := by
  refine ⟨?_,?_,h.east,h.west⟩
  · intro t
    dsimp only
    have := h.steps t
    omega
  intro t
  dsimp only
  rw [h.returns]
  omega

theorem separate {x y : Row} {a b D : Int} {P : Nat}
    (e : Center.Edge x a) (f : Center.Edge y b) (z : b-P-D<a) (T : Nat) :
    ∃ t≥T, ¬Pair x y P D t (r t) := by
  let k := (b-P-D-r T-T).toNat
  let s := T+k*p
  have g : b-↑(s+P:Nat)-D≤r s+1 := by
    have u := (h.room T k).2
    unfold s k at *
    omega
  let m := (r s-(b-↑(s+P:Nat)-D)).toNat
  have l : r (s+m*p)-↑(m*p:Nat)≤b-↑(s+P:Nat)-D := by
    have u := (h.room s m).1
    unfold m at *
    omega
  obtain ⟨t,u,_,v⟩ := separated e f h.steps z l g
  exact ⟨t,Nat.le_trans (Nat.le_add_right T _) u,v⟩

theorem mismatch {x : Row} {a D : Int} {P : Nat}
    (e : Center.Edge x a) (z : -(P:Int)<D) (T : Nat) :
    ∃ t≥T, ¬Pair x x P D t (r t) :=
  h.separate e e (by omega) T

end Route
end Rule30.Transit.Drift
