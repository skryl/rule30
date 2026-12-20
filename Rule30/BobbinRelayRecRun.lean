import Rule30.BobbinRelayRecPeriodic

/-!
Iterating the same interface. Every scan computes one prescribed block,
writes its result to a single raw site, and supplies exactly the next
stock. The version with a changed contact starts with the same stock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan Shadow.Control
set_option Elab.async false

def input (a b : Bool) (f : Program) := body a b (stock f 0)
def position (f : Program) : Nat → Nat
  | 0 => 30
  | j+1 => position f j+span (f j)
def site (f : Program) (j : Nat) := contact (position f j) (f j)
def update (f : Program) (j : Nat) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => compute (f (j+k)) (update f j v k)

def runBit (a b : Bool) (f : Program) := update f 0 (a && b)
def Active (x : Tape) (f : Program) (j : Nat) (v : Bool) :=
  Entry x (position f j) v (stock f j)

variable {x : Tape} {f : Program} {j : Nat} {v : Bool}

theorem increase (f : Program) (j : Nat) : position f j<position f (j+1) := by
  rw [position];have := cost (f j);omega

theorem farther (f : Program) {i j : Nat} (le : i≤j) : position f i≤position f j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (increase f j))

theorem inRange (f : Program) (j : Nat) :
    30+j≤position f j ∧ position f j<site f j ∧ site f j<position f (j+1) := by
  have bound (n : Nat) : 30+n≤position f n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => have := increase f n;omega
  exact ⟨bound j,by unfold site contact;omega,by rw [position];unfold site contact span;omega⟩

theorem beginHere (a b : Bool) (f : Program) : Active (input a b f) f 0 (a && b) := by
  refine ⟨?_,(raw a b (stock f 0)).2.2⟩
  have e : edit (input a b f) (a && b)=steps (input a b f) 4 := by
    funext i
    rw [edit];split
    · subst i;exact (live a b _).symm
    rfl
  have h : state (passes (edit (input a b f) (a && b)) 4) 30=key (a && b) :=
    attached a b (stock f 0) (a && b) ⟨4,by decide⟩
  rw [e,reverse_cancel] at h
  exact h

theorem Active.entry (h : Active x f j v) :
    Entry x (position f j) v (stage (f j) (stock f (j+1))) := by
  unfold Active at h
  rwa [openStock] at h

theorem Active.writes (h : Active x f j v) : scan x (site f j)=compute (f j) v :=
  output h.entry

theorem Active.next (h : Active x f j v) : Active (scan x) f (j+1) (compute (f j) v) :=
  forward h.entry

theorem Active.replaced (h : Active x f j v) (u : Bool) :
    Active (replace (scan x) (site f j) u) f (j+1) u :=
  replaceOutput h.entry u

theorem Active.many (h : Active x f j v) (k : Nat) :
    Active (passes x k) f (j+k) (update f j v k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.next

theorem active (a b : Bool) (f : Program) (j : Nat) :
    Active (passes (input a b f) j) f j (runBit a b f j) := by
  simpa only [Nat.zero_add] using (beginHere a b f).many j

theorem write (a b : Bool) (f : Program) (j : Nat) :
    passes (input a b f) (j+1) (site f j)=runBit a b f (j+1) := by
  rw [passes,(active _ _ _ _).writes,runBit,update,Nat.zero_add]

theorem redirect (a b : Bool) (f : Program) (j k : Nat) (v : Bool) :
    passes (replace (passes (input a b f) (j+1)) (site f j) v) (k+1)
      (site f (j+1+k))=update f (j+1) v (k+1) :=
  (((active a b f j).replaced v).many k).writes

end Rule30.ForwardLoom.Bobbin.Relay.Rec
