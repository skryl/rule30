import Rule30.PhaseMemory

/-!
A countdown and a signed register evolve simultaneously on disjoint
sides of a moving cut. The program length determines the initial offset,
and raw Rule 30 supplies its signed timing effect. At the physical exit
the whole left half-line is precisely the code of the sum.
-/
namespace Rule30.Ruler.Memory
open Packet
open Weighted (Q Op cells)
open CountRail (beats)
open Exit (prepared path clock engine)

def arm (z : Int) (u : List Op) (q : Q) : Row := fun j =>
  if j < 0 then phase z j else prepared u q j

theorem borders (z : Int) (u : List Op) (q : Q) :
    (∀ j < (-8448:Int)*↑z.natAbs, arm z u q j = background j) ∧
    (∀ j ≥ (83:Int)+↑(cells u), arm z u q j = false) := by
  constructor
  · intro j hj
    rw [arm,if_pos (by omega)]
    exact finite _ _ hj
  · intro j hj
    rw [arm,if_neg (by omega)]
    exact (Exit.finite _ _).2 _ hj

theorem loaded (z : Int) (u : List Op) (q : Q) : Right (arm z u q) (prepared u q) :=
  fun _ hj => if_neg (by omega)

variable {u : List Op} {q : Q} {d : Nat}

theorem synchronized (z : Int) (s : Square.finish u q = 2) (a : beats u q = 32*d)
    (k : Nat) (hk : k ≤ 32*d) :
    ∀ j < 0, frame (arm z u q) (12*k) j = frame (phase z) (12*k) j := by
  induction k with
  | zero =>
    intro j hj
    rw [origin,origin,arm,if_pos hj]
  | succ n ih =>
    have eq (i : Int) (hi : i < 27) :
        frame (arm z u q) (12*n) i = frame (phase z) (12*n) i := by
      by_cases neg : i < 0
      · exact ih (by omega) i neg
      rw [same (loaded z u q) _ _ (by omega),same (right z) _ _ (by omega)]
      exact Exit.synchronized s a n (by omega) i (by omega) hi
    intro j hj
    rw [Nat.mul_succ,add,add]
    exact light_cone (fun i lo hi => eq _ (by omega))

theorem trajectory (z : Int) (s : Square.finish u q = 2) (a : beats u q = 32*d)
    (k : Nat) (hk : k ≤ d) :
    Holds (frame (arm z u q) (384*k)) (z+↑k) ∧
    Has (frame (arm z u q) (384*k)) 0 27 (path (decide (k<d)) 0) := by
  constructor
  · intro j hj
    rw [← moves, show 384*k=12*(32*k) by omega]
    exact synchronized z s a _ (by omega) _ hj
  · intro i hi
    rw [same (loaded _ _ _) _ _ (by omega)]
    exact Exit.emitted s a k hk i hi

open ZeroTest (base full)

def offset (m : Int) (n : Nat) := m-(base n:Int)
def encode (m : Int) (u : List Op) := arm (offset m u.length) (full u) 1
def count (n : Nat) (h : Int) := ((base n:Int)+h).toNat

variable {n : Nat} {h : Int}

theorem timing (e : Square.Effect u 1 1 n h) :
    Square.finish (full u) 1 = 2 ∧ beats (full u) 1 = 32*count n h ∧
    (count n h : Int) = ↑(base n)+h := by
  obtain ⟨s,_,v⟩ := ZeroTest.layout_ok e 32 14
  refine ⟨s,?_⟩
  unfold full count base
  omega

theorem exterior (m : Int) (e : Square.Effect u 1 1 n h) :
    (∀ j < (-8448:Int)*↑(offset m n).natAbs, encode m u j = background j) ∧
    (∀ j ≥ (689:Int)+10432*↑n, encode m u j = false) := by
  obtain ⟨_,w,_⟩ := ZeroTest.layout_ok e 32 14
  rw [encode,e.length]
  have b := borders (offset m n) (ZeroTest.layout u 32 14) 1
  rw [w] at b
  exact ⟨b.1,fun _ hj => b.2 _ (by omega)⟩

theorem runs (m : Int) (e : Square.Effect u 1 1 n h) (k : Nat) (hk : k ≤ count n h) :
    Holds (frame (encode m u) (384*k)) (offset m n + ↑k) ∧
    Has (frame (encode m u) (384*k)) 0 27 (path (decide (k<count n h)) 0) := by
  obtain ⟨s,a,_⟩ := timing e
  rw [encode,e.length]
  exact trajectory _ s a _ hk

theorem result (m : Int) (e : Square.Effect u 1 1 n h) :
    Holds (frame (encode m u) (384*count n h)) (m+h) ∧
    Has (frame (encode m u) (384*count n h)) 0 27 (path false 0) := by
  have r := runs m e _ (Nat.le_refl _)
  have t := (timing e).2.2
  rw [decide_eq_false (Nat.lt_irrefl _),show offset m n + ↑(count n h) = m+h by
    unfold offset;omega] at r
  exact r

open Balance (Sign height)

theorem signed (m : Int) (w : List Sign) :
    let x := encode m (Balance.pass w)
    let d := count (2*w.length) (height w)
    (∀ k < d, Has (frame x (384*k)) 0 27 (path true 0)) ∧
    Has (frame x (384*d)) 0 27 (path false 0) ∧
    decode (frame x (384*d)) (m.natAbs+w.length) = m+height w := by
  have e : Square.Effect (Balance.pass w) 1 1 (2*w.length) (height w) :=
    Square.pass_effect w 1
  obtain ⟨r,z⟩ := result m e
  refine ⟨?_,z,decode_ok r ?_⟩
  · intro k hk
    have ok := (runs m e k (Nat.le_of_lt hk)).2
    rw [decide_eq_true hk] at ok
    exact ok
  · have := Balance.bounds w
    omega

end Rule30.Ruler.Memory
