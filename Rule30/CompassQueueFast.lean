import Rule30.CompassQueueSpliceRun
import Rule30.WatchRayHead

/-! A Queue clock with any moving header period. Its absolute initial row
is already at launch age E. A changed ray at each dyadic offset supplies
a finite search bound for every tap. No countdown space is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast
open Ruler (frame)
open Pulse (Word)
open CTS (Program)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)

structure Clock where
  x : Row
  d : Int
  P : Nat
  E : Nat
  B : Nat → Nat
  H : ∀ i≥d, frame x P i=x i
  L : ∀ j, frame x (P*2^j) (d-↑(B j))≠x (d-↑(B j))

/-- A bounded certificate for all the nonblank cells on one upper ray. -/
def Top (x : Row) (a : Int) (u : Nat) := ∀ i : Nat, x (a+↑i)=u.testBit i

namespace Top
variable {x : Row} {a : Int} {u : Nat}

theorem run (h : Top x a u) (t : Nat) : Top (frame x t) a (Ray.walk u t) := by
  intro i
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ray.walk,h]
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,←ih,←ih,←ih,frame,frame,frame,frame,
      Rule30.run,Rule30.step]
    congr 2 <;> omega

theorem higher (h : Top x a u) (k : Nat) : Top x (a+↑k) (u>>>k) := by
  intro i
  rw [Nat.testBit_shiftRight,←h]
  congr 1
  omega

theorem returns {k P : Nat} (h : Top x a u)
    (g : Ray.walk u P>>>k=u>>>k) :
    ∀ i≥a+↑k, frame x P i=x i := by
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=a+↑k+↑j := ⟨(i-(a+↑k)).toNat,by omega⟩
  rw [((h.run P).higher k) j,g,(h.higher k) j]

theorem changed (h : Top x a u) {t : Nat}
    (g : Ray.walk u t=u ^^^ 1) : Rightmost (frame x t) x a := by
  constructor
  · have e := h.run t 0
    have v := h 0
    rw [g,Nat.testBit_xor,Int.natCast_zero,Int.add_zero] at e
    rw [Int.natCast_zero,Int.add_zero] at v
    rw [e,v]
    cases u.testBit 0 <;> decide
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=a+↑j := ⟨(i-a).toNat,by omega⟩
  rw [h.run t j,h j,g,Nat.testBit_xor,show (1:Nat).testBit j=false from
    Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega : 1≤j) Nat.lt_two_pow_self),
    Bool.xor_false]

end Top

namespace Clock
variable (c : Clock)

def row (n : Nat) := frame c.x (c.P*n)
def delta (j r : Nat) := c.row (2^j) (c.d-↑r) ^^ c.x (c.d-↑r)
def distance (j : Nat) := Odometer.first (c.delta j) (c.B j)
def tap (j : Nat) := c.d-↑(c.distance j)
def table (k : Nat) (y : Row) : Word :=
  List.ofFn fun i : Fin k => frame y (c.P-1) (c.d+1+↑i.val)
def Enabled (p : Program) := c.table (data p).length c.x=data p

theorem positive : 0<c.P := by
  have h := c.L 0
  by_cases e : c.P=0
  · rw [e,Nat.zero_mul,Ruler.origin] at h
    contradiction
  omega

theorem zero : c.row 0=c.x := by rw [row,Nat.mul_zero,Ruler.origin]

theorem add (n m : Nat) : c.row (n+m)=frame (c.row n) (c.P*m) := by
  rw [row,Nat.mul_add,Ruler.add];rfl

theorem fixed (n : Nat) : ∀ i≥c.d, c.row n i=c.x i := by
  induction n with
  | zero => rw [c.zero];exact fun _ _ => rfl
  | succ n ih =>
    intro i hi
    rw [c.add,Nat.mul_one,Ruler.same ih _ _ hi,c.H _ hi]

theorem read {p : Program} (h : c.Enabled p) (n : Nat) :
    c.table (data p).length (c.row n)=data p := by
  apply Eq.trans _ h
  unfold table
  congr 1
  funext i
  exact Ruler.same (c.fixed n) _ _ (by omega)

theorem calibration {p : Program} {a : Int} {u k : Nat}
    (h : Top c.x a u) (d : c.d=a+↑k)
    (g : (List.ofFn fun i : Fin (data p).length =>
      (Ray.walk u (c.P-1)).testBit (k+1+i.val))=data p) : c.Enabled p := by
  apply Eq.trans _ g
  unfold table
  congr 1
  funext i
  rw [←h.run _ (k+1+i.val),d]
  congr 1
  omega

theorem change (j : Nat) : Rightmost (c.row (2^j)) c.x (c.tap j) := by
  obtain ⟨_,w,h⟩ := Odometer.first_spec (c.delta j) (c.B j)
  constructor
  · intro e
    have z : c.delta j (c.distance j)=false := by
      rw [delta,show c.d-↑(c.distance j)=c.tap j from rfl,e,Bool.xor_self]
    rw [show c.tap j=c.d-↑(c.B j) by rw [tap,show c.distance j=c.B j from h z]] at e
    exact c.L j e
  intro i hi
  by_cases p : i≤c.d
  · have z : c.delta j (c.d-i).toNat=false := w _ (by change (c.d-i).toNat<c.distance j;unfold tap at hi;omega)
    rw [delta,show c.d-↑(c.d-i).toNat=i by omega] at z
    exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ z
  exact c.fixed _ _ (by omega)

theorem locate {a : Int} {u : Nat} (h : Top c.x a u) (j : Nat)
    (g : Ray.walk u (c.P*2^j)=u ^^^ 1) : c.tap j=a := by
  have z := h.changed g
  have e := c.change j
  rcases Int.lt_trichotomy (c.tap j) a with b|b|b
  · exact False.elim (z.1 (e.2 _ b))
  · exact b
  exact False.elim (e.1 (z.2 _ b))

theorem front (n j : Nat) : Rightmost (c.row (n+2^j)) (c.row n) (c.tap j) := by
  rw [Nat.add_comm,c.add]
  exact Ruler.front (c.change j) _

theorem decrease (j : Nat) : c.tap (j+1)<c.tap j := by
  have h := (c.change (j+1)).1
  rw [Nat.pow_succ,Nat.mul_two] at h
  have a := c.front (2^j) j
  have b := c.change j
  rcases Int.lt_trichotomy (c.tap (j+1)) (c.tap j) with v|v|v
  · exact v
  · rw [v] at h
    exact False.elim (h (by rw [Bool.eq_not_of_ne a.1,Bool.eq_not_of_ne b.1,Bool.not_not]))
  exact False.elim (h ((a.2 _ v).trans (b.2 _ v)))

theorem decreasing {j k : Nat} (e : j<k) : c.tap k<c.tap j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j=k
    · rw [eq];exact c.decrease k
    exact Int.lt_trans (c.decrease k) (ih (by omega))

end Clock
end Rule30.Rotor.Front.Pair.Compass.Queue.Fast
