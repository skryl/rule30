import Rule30.CompassGrowthCounterTableFastReject
import Rule30.TwoRayROM
import Rule30.Plan.Packed

/-!
A packed instruction pointer. Its low bits are the entire
self-delimiting finite table. Its high bits select the current
label. A single decoder works for every table size.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
open Arithmetic (Agree)
open Two.Ray.ROM (length bits takeLabel decode)

def size (k : Nat) := length k+k
def limit (k : Nat) := 2^size k-1

theorem base (k : Nat) : limit k+1=2^size k := by
  have := Nat.two_pow_pos (size k)
  unfold limit
  omega

variable {k : Nat} (p : Program k) (q : Label k)

def record (i : Nat) :=
  if i<length k then bits p i else decide (i-length k=q.val)

def tag : Label (limit k) := ⟨Plan.Packed.pack (record p q) (size k),by
  rw [base]
  exact Plan.Packed.pack_lt _ _⟩

def index (k : Nat) (a : Label (limit k)) : Label k :=
  takeLabel (fun i => a.val.testBit (length k+i)) k

theorem field (i : Nat) (l : i<size k) : (tag p q).val.testBit i=record p q i := by
  simp [tag,Plan.Packed.pack_bit,l]

theorem current : index k (tag p q)=q := by
  apply Two.Ray.ROM.take_eq
  intro i l
  rw [field _ _ _ (by unfold size;omega),record,if_neg (by omega),Nat.add_sub_cancel_left]

theorem portion {n : Nat} (a : n%(limit k+1)=(tag p q).val) :
    Agree (length k) n.testBit (bits p) := by
  intro i l
  have d : i<size k := by unfold size;omega
  have e := congrArg (fun t : Nat => t.testBit i) a
  dsimp only at e
  rw [field p q i d,record,if_pos l,base,Nat.testBit_mod_two_pow,
    decide_eq_true d,Bool.true_and] at e
  exact e

/-- Invoke a single reader on the table carried by the integer. -/
def consult {α : Type} (n : Nat) (f : ∀ j, Program j → α) : α :=
  let m := Odometer.first n.testBit (n.log2+1)
  f m (decode n.testBit m)

theorem lookup {n : Nat} (a : n%(limit k+1)=(tag p q).val)
    {α : Type} (f : ∀ j, Program j → α) : consult n f=f k p := by
  have g := portion p q a
  have e : n.testBit k=true := by
    rw [g _ (by unfold length;omega),bits,if_pos (Nat.le_refl _),decide_eq_true rfl]
  have b : 2^k≤n := by
    apply Nat.le_of_not_gt
    intro y
    rw [Nat.testBit_lt_two_pow y] at e
    contradiction
  have d : k≤n.log2 := (Nat.le_log2 (by have := Nat.two_pow_pos k;omega)).mpr b
  rw [consult,Two.Ray.ROM.header g (show k≤n.log2+1 by omega),Two.Ray.ROM.recover g]

theorem used {α : Type} (f : ∀ j, Program j → α) :
    consult (tag p q).val f=f k p :=
  lookup p q (Nat.mod_eq_of_lt (tag p q).isLt) f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
