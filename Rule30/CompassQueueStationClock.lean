import Rule30.CompassQueueStationEvent

/-!
A rising edge can be found on the blank panel, without either input
row. Two phases one stride apart then put opposite bits on a fixed
tap at the same time. The clock calculation uses strobes throughout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station

def seek (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let x := seek f n
    if x=0 then if f (n+1) then n+1 else 0 else x

theorem scans (f : Nat → Bool) (a : f 0=false) (n : Nat) :
    (seek f n=0 ∧ ∀ i≤n, f i=false) ∨
    (0<seek f n ∧ seek f n≤n ∧ f (seek f n)=true ∧ ∀ i<seek f n, f i=false) := by
  induction n with
  | zero =>
    exact .inl ⟨rfl,fun i h => by rwa [show i=0 by omega]⟩
  | succ n ih =>
    rcases ih with ⟨z,g⟩|⟨p,h,e,u⟩
    · rw [seek,z,if_pos rfl]
      cases b : f (n+1)
      · left
        rw [if_neg (by decide : ¬false=true)]
        refine ⟨rfl,?_⟩
        intro i hi
        by_cases d : i=n+1
        · rwa [d]
        exact g i (by omega)
      right
      rw [if_pos rfl]
      exact ⟨by omega,Nat.le_refl _,b,fun i l => g _ (by omega)⟩
    right
    rw [seek,if_neg (by omega : ¬seek f n=0)]
    exact ⟨p,by omega,e,u⟩

variable (q : Panel)

def test (d k n : Nat) := q.stream (2^d*n) (q.tap k)
def rise (d k : Nat) := 2^d*seek (test q d k) (2^(k-d))
def target (d k : Nat) := rise q d k+2^k*3

theorem rising {d k : Nat} (h : d≤k) :
    2^d≤rise q d k ∧ rise q d k≤2^k ∧
    q.stream (rise q d k) (q.tap k)=true ∧
    q.stream (rise q d k-2^d) (q.tap k)=false := by
  have a : test q d k 0=false := by rw [test,Nat.mul_zero,q.starts]
  have e : 2^d*2^(k-d)=2^k := by rw [←Nat.pow_add,Nat.add_sub_of_le h]
  have b : test q d k (2^(k-d))=true := by
    rw [test,e,←Nat.mul_one (2^k),q.active]
    decide
  rcases scans _ a (2^(k-d)) with ⟨_,v⟩|⟨lo,hi,p,f⟩
  · have := v _ (Nat.le_refl _)
    rw [b] at this
    contradiction
  refine ⟨?_,?_,p,?_⟩
  · exact Nat.le_mul_of_pos_right _ lo
  · exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_of_eq e)
  let i := seek (test q d k) (2^(k-d))
  have z : 0<i := lo
  have r : rise q d k-2^d=2^d*(i-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    rfl
  rw [r]
  exact f _ (by change i-1<i;omega)

theorem contrast {d k : Nat} (h : d≤k) :
    q.stream (target q d k) (q.tap k)=false ∧
    q.stream (target q d k-2^d) (q.tap k)=true := by
  obtain ⟨lo,_,g,f⟩ := rising q h
  rw [target,show rise q d k+2^k*3-2^d=rise q d k-2^d+2^k*3 by omega,
    q.stride,q.stride,g,f]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Station
