import Rule30.DyadicProgram

/-!
The phase choices have a finite physical realization. Only a bounded
segment of the row is copied. It may be followed by any left exterior,
including a common blank one. Every prescribed output is at one fixed
ray and tick independent of the data.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

namespace Tower
variable (c : Tower)

def patch (m n : Nat) : Row :=
  fun j => if j<c.loc n then false else c.state m j

theorem patch_agrees (m n t : Nat) (j : Int) (hj : c.loc n≤j) :
    right (c.patch m n) t j=right (c.state m) t j := by
  apply Spatial.cone
  intro l _
  rw [patch,if_neg (by omega)]

theorem controller (m n i : Nat) (le : i≤n) :
    right (c.patch m (2*n)) (c.stride*start i) (c.loc (2*i))=c.first m i := by
  rw [c.patch_agrees _ _ _ _ (by
    by_cases e : i=n
    · simp [e]
    exact Int.le_of_lt (c.order (by omega))),c.step]
  rfl

def prepare (n : Nat) (x : Bool) (y z : Bits) :=
  c.patch (c.compile n x y z) (2*n)

theorem computes (n : Nat) (x : Bool) (y z : Bits) (i : Nat) (le : i≤n) :
    right (c.prepare n x y z) (c.stride*start i) (c.loc (2*i))=compute x y z i := by
  rw [prepare,c.controller _ _ _ le]
  exact (c.compiled n x y z).2.values _ le

theorem old_inputs (n : Nat) (x : Bool) (y z : Bits) (i : Nat) (lt : i<n) :
    let p := c.opcode (c.words.dial (raw x y z) (2*i)) i
    let r := right (c.prepare n x y z) (c.stride*start i)
    r (c.loc (2*i+1))=(y i ^^ p.y) ∧
    r (c.loc (2*i+2))=(z i ^^ p.z ^^ (p.x && y i)) := by
  dsimp only
  have f := (c.compiled n x y z).2.physical i lt
  rw [prepare,c.patch_agrees _ _ _ _ (Int.le_of_lt (c.order (by omega))),
      c.patch_agrees _ _ _ _ (by
        by_cases e : 2*i+2=2*n
        · simp [e]
        exact Int.le_of_lt (c.order (by omega))),c.step]
  exact ⟨f.2.1,f.2.2.1⟩

/-- If the incoming phase changes by its top half-cycle, clipping just
below that top digit leaves only one initial site different. -/
theorem single (m n : Nat) :
    c.patch (m+2^n) n=Forward.put (c.patch m n) (c.loc n) (!(c.state m (c.loc n))) := by
  funext j
  rw [patch,Forward.put]
  by_cases e : j=c.loc n
  · subst j;rw [if_neg (by omega),if_pos rfl,(c.lift _ _).different]
  rw [if_neg e,patch]
  split
  · rfl
  exact (c.lift _ _).above _ (by omega)

/-- The corresponding record change is exactly the last logical
target. All earlier input slots and the mask of the final gate agree. -/
theorem final_slot (m i : Nat) :
    let n := 2*i+2
    Same n (c.words.read (m+2^n)) (c.words.read m) ∧
    c.opcode (m+2^n) i=c.opcode m i ∧
    c.target (m+2^n) i=(!c.target m i) ∧
    c.first (m+2^n) (i+1)=(!c.first m (i+1)) := by
  refine ⟨c.words.prior _ _,c.shifted_opcode _ _ _ (by omega),c.next_target _ _,?_⟩
  unfold first atGate
  rw [show 2*(i+1)=2*i+2 by omega,
      show m+2^(2*i+2)+start (i+1)=m+start (i+1)+2^(2*i+2) by omega,
      (c.lift _ _).different]

end Tower

/-- A single reference seed, regardless of the length and data. -/
def reference := machine [] true

theorem blanks (m n : Nat) (j : Int) (h : j<reference.loc n ∨ 0<j) :
    reference.patch m n j=false := by
  rw [Tower.patch]
  split
  · rfl
  exact Mini.Contact.quiet (Switch.blank _ _) _ _ (by omega)

theorem finite (n : Nat) (x : Bool) (y z : Bits) (j : Int)
    (h : j< -155-32*↑(2^(2*n):Nat) ∨ 0<j) : reference.prepare n x y z j=false := by
  apply blanks
  have e := (bounds [] true (2*n)).2
  change j< -↑(depth (Switch.row (Switch.pad []) true) (radius []) (2*n)) ∨ 0<j
  simp only [List.length_nil] at e
  omega

end Rule30.Dyadic
