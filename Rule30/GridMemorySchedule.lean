import Rule30.GridMemoryWidth

/-!
Concrete dates on the uninterrupted three-tick chain. Taking
successive powers of four gives arbitrarily large word lengths.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (beginTime)
open Product (state)

def size (k : Nat) := 2^(2*k+4)
def width (k : Nat) := size k/2-6
def turn (k : Nat) := (size k-10)/3
def later (k : Nat) := (2*size k-11)/3

theorem next_size (k : Nat) : size (k+1)=4*size k := by
  unfold size
  rw [show 2*(k+1)+4=2*k+4+2 by omega,Nat.pow_add,Nat.mul_comm]

theorem shape (k : Nat) : k+16≤size k ∧ size k%6=4 := by
  induction k with
  | zero => decide
  | succ k ih => rw [next_size];omega

theorem times (k : Nat) :
    size k-1=beginTime 0+2*width k+1+1 ∧
    size k-1=beginTime 0+3*turn k ∧
    2*size k-1=beginTime 0+2*(size k-7)+1+3 ∧
    3*later k=2*(size k-7)+3 := by
  have := shape k
  rw [show beginTime 0=9 from rfl]
  unfold width turn later
  omega

/-- On a two-record promise, one common switch word realizes any
two requested answers at a single operation of the chain. -/
theorem program (k : Nat) (p : Data) {x z : Digits} (d : ¬Product.Same x z (width k))
    (a b : Bool) :
    ∃ y u,bounded (width k) y ∧
      state 0 p (mix (packed (width k) x u) y) (turn k)=a ∧
      state 0 p (mix (packed (width k) z u) y) (turn k)=b := by
  have := shape k
  obtain ⟨y,u,g,l,r⟩ := choose p d (times k).1
    (h:=2*k+4) (by change size k-1+1=size k;omega) a b
  rw [(times k).2.1] at l r
  exact ⟨y,u,g,l,r⟩

theorem earlier_capacity {σ : Type} (k : Nat) (p : Data)
    (store : Digits → σ) (decode : σ → Digits → Bool → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ x y u,bounded (width k) y →
      decode (store x) y u=state 0 p (mix (packed (width k) x u) y) (turn k)) :
    2^(width k)≤pool.length := by
  apply read_capacity (h:=2*k+4) p (times k).1 _ store decode pool cover
  · rw [(times k).2.1]
    exact ok
  have := shape k
  change size k-1+1=size k
  omega

/-- The later test concerns the physical use of a generated result.
Its data capacity at operation later k is size k minus six bits. -/
theorem later_capacity {σ : Type} (k : Nat) (p : Data)
    (store : Digits → σ) (decode : σ → Digits → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ x y,bounded (size k-5) y →
      decode (store x) y=use 0 p (later k) (packed (size k-6) x false) y) :
    2^(size k-6)≤pool.length := by
  have := shape k
  have a : 2*size k-1+1=2^(2*k+5) := by
    rw [show 2*k+5=2*k+4+1 by omega,Nat.pow_succ]
    change 2*size k-1+1=size k*2
    omega
  have b : size k-7+1=size k-6 := by omega
  have c : size k-7+2=size k-5 := by omega
  have q := use_capacity p (times k).2.2.1 (times k).2.2.2 a store decode pool cover
  rw [b,c] at q
  exact q ok

end Rule30.Grid.Interleaved
