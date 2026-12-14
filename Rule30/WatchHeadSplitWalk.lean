import Rule30.WatchHeadSplitCycle

/-!
All logical instructions on the same orbit. Every complete round
returns both balances and advances the unbounded lap count by one.
The two original amounts can be chosen independently.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

structure Point where
  value : State
  lap : Nat
  tick : Nat

def walk (k : Nat) (v : State) (z : Nat) : Nat → Point
  | 0 => ⟨v,z,0⟩
  | i+1 =>
    let old := walk k v z i
    let q := old.value
    ⟨q.next,q.lap old.lap,old.tick+(source k q.sum).period*q.cost k⟩

theorem repeated {k : Nat} {v : State} (h : v.Valid k) (z i : Nat) :
    let u := walk k v z i
    u.value.Valid k ∧ u.value.sum=v.sum ∧
    frame (encode k v z) u.tick=encode k u.value u.lap := by
  induction i with
  | zero => exact ⟨h,rfl,Ruler.origin _⟩
  | succ i ih =>
    dsimp only [walk]
    rw [Ruler.add,ih.2.2,execute ih.1,next_sum]
    exact ⟨valid ih.1,ih.2.1,rfl⟩

theorem increasing {k : Nat} {v : State} (h : v.Valid k) (z i : Nat) :
    (walk k v z i).tick < (walk k v z (i+1)).tick := by
  let p := walk k v z i
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (source k p.value.sum).active
    (cost_pos (repeated h z i).1))

theorem simulation {k : Nat} {v : State} (h : v.Valid k) (z i w : Nat) :
    let p := walk k v z i
    let x := frame (encode k v z) p.tick
    read k x = p.value ∧ readLaps k w x=p.lap%2^w ∧
    (flag (source k v.sum) k x ↔ p.value.available=0) := by
  dsimp only
  have r := repeated h z i
  rw [r.2.2]
  have a := recovered r.1 (walk k v z i).lap w
  have b := (sensor r.1 (walk k v z i).lap).1
  rw [r.2.1] at b
  exact ⟨a.1,a.2,b⟩

/-- Exact timing for a full round, including all padding. -/
theorem round (k : Nat) (v : State) (z r : Nat) :
    frame (encode k v z) ((source k v.sum).period * (size k * (2*r))) =
      encode k v (z+r) := by
  rw [encode,encode,Train.forever]
  have f : v.index k z + size k*(2*r) = v.index k (z+r) := by
    rw [State.index,State.index,rank,rank,
      show 2*(z+r)+v.back.toNat=2*z+v.back.toNat+2*r by omega,Nat.mul_add (size k) (2*z+v.back.toNat) (2*r),
      Nat.add_assoc]
  rw [f]

theorem unbounded {k : Nat} {v : State} (h : v.Valid k) (z m : Nat) :
    ∃ t b, m<b ∧ frame (encode k v z) t=encode k v b ∧
      ∀ w, readLaps k w (frame (encode k v z) t)=b%2^w := by
  refine ⟨_,_,show m<z+(m+1) by omega,round k v z (m+1),fun w => ?_⟩
  rw [round]
  exact (recovered h _ w).2

def endpoint (k : Nat) (v : State) (r : Nat) := v.available+size k*r

theorem endpoint_spec {k : Nat} {v : State} (h : v.Valid k) (z r : Nat) :
    let n := v.index k z + endpoint k v r
    low k n=0 ∧ high k n=2*z+v.back.toNat+r ∧
    direction k n = (v.back ^^ odd r) := by
  have u : v.index k z + endpoint k v r = rank k 0 (2*z+v.back.toNat+r) := by
    have a := available_le v
    have b := h.2
    rw [State.index,endpoint,rank,rank,Nat.mul_add (size k) (2*z+v.back.toNat) r]
    omega
  dsimp only
  rw [u]
  have d := coordinates k 0 (2*z+v.back.toNat+r) (positive k)
  refine ⟨d.1,d.2,?_⟩
  rw [direction,d.2]
  cases v.back <;> simp [odd]
  by_cases h : r%2=1
  · simp [h,show (2*z+1+r)%2=0 by omega]
  simp [h,show (2*z+1+r)%2=1 by omega]

theorem first_leg {k : Nat} {v : State} (h : v.Valid k) (z t : Nat)
    (ht : t≤v.available) :
    let x := frame (encode k v z) ((source k v.sum).period*t)
    read k x=place v.back (v.available-t) (v.sum-v.available+t) := by
  have b := available_le v
  have a := h.2
  have u : v.index k z+t=rank k (v.available-t) (2*z+v.back.toNat) := by
    rw [State.index,rank,rank]
    omega
  have q := coordinates k (v.available-t) (2*z+v.back.toNat) (by omega)
  dsimp only
  rw [encode,Train.forever,read_exact h.2,u,state,direction,q.1,q.2,distribute,
    Nat.min_eq_right (show v.available-t ≤ v.sum by omega),
    show v.sum-(v.available-t)=v.sum-v.available+t by omega]
  cases v.back <;> simp [odd]

end Rule30.HeadSplit
