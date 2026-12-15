import Rule30.Simulation

/-!
Find the entire zero interval of a signed counter. A step holds the
counter or subtracts one. A known positive loss every 32 steps lets
us jump to a bracket of length 64, whatever the starting value.
-/
namespace Rule30.Double.Schedule

private def seek (f : Int → Int) (u : Int) : Nat → Int
  | 0 => u
  | n+1 => if f u ≤ 0 then u else seek f (u+1) n

private theorem seek_spec (f : Int → Int) (u : Int) (n : Nat)
    (lo : 0 < f (u-1)) (hi : f (u+n) ≤ 0) :
    0 < f (seek f u n - 1) ∧ f (seek f u n) ≤ 0 := by
  induction n generalizing u with
  | zero => simpa [seek] using And.intro lo hi
  | succ n ih =>
    rw [seek]
    split
    · exact ⟨lo,by assumption⟩
    · exact ih (u+1) (by rw [Int.add_sub_cancel]; omega)
        (by rw [show u+1+n=u+↑(n+1:Nat) by omega]; exact hi)

private theorem decreasing {f : Int → Int}
    (step : ∀ i, f (i+1) = f i ∨ f (i+1) = f i - 1)
    {i j : Int} (le : i ≤ j) : f j ≤ f i := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, j=i+n := ⟨(j-i).toNat,by omega⟩
  clear le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i+↑(n+1:Nat)=i+n+1 by omega]
    have := step (i+n)
    omega

def start (f : Int → Int) (loss : Int) : Int :=
  seek f (32*(f 0 / loss - 1)) 64

def finish (f : Int → Int) (loss : Int) : Int :=
  start (fun i => f i + 1) loss - 1

private theorem crossing (f : Int → Int) (loss : Int) (pos : 0 < loss)
    (step : ∀ i, f (i+1) = f i ∨ f (i+1) = f i - 1)
    (blocks : ∀ q : Int, f (32*q) = f 0 - loss*q) :
    f (start f loss) = 0 ∧ ∀ i, f i ≤ 0 ↔ start f loss ≤ i := by
  let q := f 0 / loss
  have eq : f 0 % loss + loss*q = f 0 := Int.emod_add_ediv _ _
  have low := Int.emod_nonneg (f 0) (by omega : loss ≠ 0)
  have high := Int.emod_lt_of_pos (f 0) pos
  have l : 0 < f (32*(q-1)) := by
    rw [blocks,Int.mul_sub,Int.mul_one]
    omega
  have h : f (32*(q-1)+↑(64:Nat)) ≤ 0 := by
    rw [show 32*(q-1)+↑(64:Nat)=32*(q+1) by omega,blocks,Int.mul_add,Int.mul_one]
    omega
  have p := decreasing step (show 32*(q-1)-1 ≤ 32*(q-1) by omega)
  obtain ⟨u,v⟩ : 0 < f (start f loss - 1) ∧ f (start f loss) ≤ 0 :=
    seek_spec f (32*(q-1)) 64 (by omega) h
  constructor
  · have a := step (start f loss - 1)
    rw [Int.sub_add_cancel] at a
    omega
  intro i
  constructor
  · intro hi
    by_cases le : i ≤ start f loss - 1
    · have := decreasing step le
      omega
    omega
  · exact fun le => Int.le_trans (decreasing step le) v

theorem interval (f : Int → Int) (loss : Int) (pos : 0 < loss)
    (step : ∀ i, f (i+1) = f i ∨ f (i+1) = f i - 1)
    (blocks : ∀ q : Int, f (32*q) = f 0 - loss*q) :
    start f loss ≤ finish f loss ∧
      ∀ i, f i = 0 ↔ start f loss ≤ i ∧ i ≤ finish f loss := by
  obtain ⟨z,u⟩ := crossing f loss pos step blocks
  have v := (crossing (fun i => f i + 1) loss pos
    (fun i => by have := step i; dsimp; omega)
    (fun q => by have := blocks q; dsimp; omega)).2
  unfold finish
  constructor
  · have := v (start f loss)
    omega
  · intro i
    have := u i
    have := v i
    omega

end Rule30.Double.Schedule
