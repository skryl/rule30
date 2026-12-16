import Rule30.ForwardLoomB75PulseStation
import Rule30.Plan.Packed
import Std.Data.HashSet.Lemmas

/-! A finite window of the B75 Pulse receiver. A fresh eastern bit
at every tick may add spurious paths, but it retains every real run. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseCut
open ForwardLoom.B75.Pulse Plan.Packed
set_option Elab.async false

def view (n : Nat) (x : Row) := pack (fun i => x (↑i+1)) n

def begin := [0,3,7,11,16,23,24,27,31]

theorem start {x : Row} (a : Ready x) (e : packet x≠19) : view 5 x ∈ begin := by
  have w : view 5 x=packet x := by
    change (((if x 5 then 16 else 0) |||
      ((if x 4 then 8 else 0) ||| ((if x 3 then 4 else 0) |||
        ((if x 2 then 2 else 0) ||| ((if x 1 then 1 else 0) ||| 0))))) =
      bits (x 1) (x 2) (x 3) (x 4) (x 5))
    generalize x 1 = b, x 2 = c, x 3 = d, x 4 = f, x 5 = g
    revert b c d f g
    decide +kernel
  rw [w]
  exact (by decide +kernel : ∀u : Fin 32,
    (mask (event u.val) 0).testBit u.val=true → u.val≠19 → u.val∈begin)
    ⟨_,bound _⟩ a.2 e

def grow (n : Nat) (w : List Nat) := w.flatMap fun v => [v, (2^n) ||| v]

theorem lift {n : Nat} {x : Row} {w : List Nat}
    (a : view n x∈w) : view (n+1) x∈grow n w := by
  refine List.mem_flatMap.mpr ⟨_,a,?_⟩
  unfold view
  rw [pack]
  cases x (↑n+1) <;> simp

def pin (n v : Nat) (l r : Bool) := join 1 1 l.toNat (join 1 n v r.toNat)

def tick (n k v : Nat) (r : Bool) :=
  update 1 (pin n v (clock k) r) &&& ones n

private theorem raw (n : Nat) (x : Row) (i : Nat) (e : i<n+2) :
    bit 1 (pin n (view n x) (x 0) (x (↑n+1))) i 0 = x i := by
  unfold pin
  cases i with
  | zero =>
    rw [join_left (by decide) (by decide)]
    cases h : x 0 <;> simp [bit,h]
  | succ i =>
    rw [join_right (by omega),Nat.succ_sub_one]
    by_cases h : i<n
    · rw [join_left (by decide) h]
      simp [bit,view,pack_bit,h]
    · rw [join_right (by omega),show i=n by omega,Nat.sub_self]
      cases h' : x (↑n+1) <;> simp [bit,h']

theorem move {x : Row} {k : Nat} (h : West x k) (n : Nat) :
    view n (step x) = tick n k (view n x) (x (↑n+1)) := by
  have a := h 0
  simp only [Int.natCast_zero,Int.neg_zero,head] at a
  apply Nat.eq_of_testBit_eq
  intro i
  rw [tick,←a,Nat.testBit_and,ones_bit,view,pack_bit]
  by_cases e : i<n
  · have z := update_bit (L:=1) (i:=i) (j:=0) (pin n (view n x) (x 0) (x (↑n+1)))
    rw [raw n x i (by omega),raw n x (i+1) (by omega),raw n x (i+2) (by omega)] at z
    simp only [bit,Nat.one_mul,Nat.add_zero] at z
    rw [z]
    simp only [e,decide_true,Bool.true_and,Bool.and_true,step]
    congr 2 <;> omega
  · simp [e]

def reach (n v : Nat) : Nat → List Nat
  | 0 => [v]
  | k+1 => (Std.HashSet.ofList ((reach n v k).flatMap fun t =>
      [tick n k t false,tick n k t true])).toList

theorem edge {x : Row} (h : Ready x) (n k : Nat) (l : k≤8) :
    view n (run x k)∈reach n (view n x) k := by
  induction k with
  | zero => exact List.mem_singleton_self _
  | succ k ih =>
    rw [reach,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,
      Std.HashSet.contains_ofList,List.contains_iff_mem]
    refine List.mem_flatMap.mpr ⟨_,ih (by omega),?_⟩
    rw [run,move (h.through k (by omega)).1 n]
    cases (run x k) (↑n+1) <;> simp

end Rule30.DoubleRelay.Bobbin.Track.PulseCut
