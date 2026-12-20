import Rule30.RingReleaseAddress
import Rule30.RingChoiceGuard

/-! Independent banks on one clock. The guard clears the incoming
carries without looking at any of the operands. The capacity and
the number of scheduled writes are fixed when the row is prepared.
No initial site depends on two operands, even within one bank. -/
namespace Rule30.RingRelease.Array
open RingScan
open RingChoice (fence guard Guarded isolated origin band Reset)
set_option Elab.async false
set_option maxHeartbeats 900000

abbrev Fields := Nat → Program
def stepSize (n : Nat) := fence (size n)+size n
def edge (n j : Nat) := stepSize n*j
def base (n j : Nat) := edge n j+fence (size n)
def cell (n : Nat) (f : Program) := put (fence (size n)) (guard (size n)) (board f n)
def seed (n m : Nat) (f : Fields) : Tape := fun i =>
  if i<edge n m then cell n (f (i/stepSize n)) (i%stepSize n) else false
def line (n m : Nat) (f : Fields) := row (seed n m f)

variable {n m j : Nat}

theorem pos (n : Nat) : 0<stepSize n := by unfold stepSize fence;omega

theorem limit (n j : Nat) : edge n (j+1)=base n j+size n := by
  unfold edge base edge
  rw [Nat.mul_succ,stepSize,Nat.add_assoc]

theorem inside (n : Nat) (a : j<m) : base n j+size n≤edge n m := by
  rw [←limit];exact Nat.mul_le_mul_left _ a

theorem outside (n m : Nat) (f : Fields) (i : Int) (e : i>0 ∨ i≤-↑(edge n m)) :
    line n m f i=false := by
  rw [line,row]
  split
  · rfl
  rw [seed,if_neg (by omega)]

theorem variables (n m i : Nat) : ∃b : Fields → Bool,
    (b=(fun _ => false) ∨ ∃j<m,∃k<n,∃a,One a ∧ b=(fun f => a (f j k))) ∧
    ∀ f g,b f=b g → seed n m f i=seed n m g i := by
  by_cases e : i<edge n m
  · have r : i/stepSize n<m := (Nat.div_lt_iff_lt_mul (pos _)).mpr (by
      rw [Nat.mul_comm];exact e)
    by_cases b : i%stepSize n<fence (size n)
    · refine ⟨_,.inl rfl,fun _ _ _ => ?_⟩
      simp only [seed,e,if_true,cell,left _ _ b]
    obtain ⟨x,l,h⟩ := separate n (i%stepSize n-fence (size n))
    refine ⟨fun f => x (f (i/stepSize n)),?_,fun f g p => ?_⟩
    · rcases l with rfl|⟨k,z,a,s,rfl⟩
      · exact .inl rfl
      exact .inr ⟨_,r,k,z,a,s,rfl⟩
    simp only [seed,e,if_true,cell,put,if_neg b,h _ _ p]
  exact ⟨_,.inl rfl,fun _ _ _ => by simp [seed,e]⟩

theorem atCell (f : Fields) (a : j<m) (i : Nat) (l : i<stepSize n) :
    seed n m f (edge n j+i)=cell n (f j) i := by
  have p := pos n
  have r := inside n a
  have u : edge n j+i<edge n m := by rw [base] at r; unfold stepSize at l;omega
  rw [seed,if_pos u,edge,Nat.mul_add_div p,Nat.div_eq_of_lt l,Nat.add_zero,
      Nat.add_comm _ i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem guardAt (f : Fields) (a : j<m) : Guarded (seed n m f) (edge n j) (size n) := by
  intro i l
  rw [atCell f a _ (by unfold stepSize;omega),cell,left _ _ l]

theorem safe (f : Fields) (a : j<m) : Reset (seed n m f) (base n j) (size n) :=
  (guardAt f a).reset

theorem values (f : Fields) (a : j<m) :
    band (seed n m f) (board (f j) n) (base n j) 0 (size n) := by
  intro i l
  rw [base,Nat.add_assoc,atCell f a _ (by unfold stepSize;omega),cell,right,Nat.zero_add]

theorem portion (f : Fields) (a : j<m) (t : Nat) (l : t≤size n) (i : Nat) (b : i<size n) :
    passes (seed n m f) t (base n j+i)=passes (board (f j) n) t i := by
  have e := isolated (safe f a) (origin _ _) (values f a) t l i b
  rwa [Nat.zero_add] at e

end Rule30.RingRelease.Array
