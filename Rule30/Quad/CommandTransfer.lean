import Rule30.Quad.CommandProgram

/-!
A single earlier result enables or disables the following gate
on the actual evolving tape. For NAND and implication, a zero
result makes the next output unconditionally one, and a one
result makes the next output depend on site 7. The criterion
holds even if changing the result also changes the later tape.
-/
namespace Rule30.Quad.Command
open Motion (Left Tape)
open ReturnMemory (Out)
open Fresh (assign)
open Center.Cycle (Member)

def Read (x : Row) (v : Tape) := Left x 0 (sensor v)

variable {x y : Row} {p q : Bool} {v : Tape} {op : Op}

theorem Read.replace (h : Read x v) (b : Bool) : Read (assign x 1 b) v := by
  intro i
  rw [assign,if_neg (by omega)]
  exact h i

theorem Read.next (h : Read x v) : Input (run x 264) v (x 1) := by
  have i := Adapter.input (j:=1) h
  have m := Compact.processor.execute (v:=plan v) (b:=x 1) i
  change Left (run (run x 10) 17) (-21) (plan v) ∧
    Out (run (run x 10) 17) (-21) (!(x 1)) at m
  have z := m.2.advance (y:=head v) (k:=21) m.1 (top v)
  have a := arrive (p:=x 1) z.1 z.2
  rw [←run_add,←run_add,←run_add] at a
  exact a

theorem Read.sent (h : Read x v) (b : Bool) :
    Input (run (assign x 1 b) 264) v b := by
  have z := (h.replace b).next
  rw [show assign x 1 b 1=b by simp [assign]] at z
  exact z

theorem Input.slot (h : Input x v p) (b : Bool) : Input (assign x 7 b) v p := by
  apply make
  · intro i
    rw [assign,if_neg (by omega)]
    exact h.left i
  · rw [assign,if_neg (by decide),h.data]
  intro j lo hi
  rw [assign,if_neg (by omega),show j=1+↑(j-1).toNat by omega,h.digits (by omega),
    if_neg (by omega)]

theorem Input.set (h : Input x (controller op v) p) (b : Bool) :
    run (assign x 7 b) 8 1=apply op p b ∧
    Input (run (assign x 7 b) 272) v (apply op p b) := by
  have u := h.slot b
  have c : assign x 7 b 7=b := by simp [assign]
  rw [u.run8.2,c]
  have z := u.round
  rw [c] at z
  exact ⟨rfl,z⟩

def port (x : Row) := run x 264
def use (x : Row) (b : Bool) := run (assign (port x) 7 b) 8 1
def enabled (x : Row) := use x false≠use x true
def selective (op : Op) := op=Op.nand ∨ op=Op.imply ∨ op=Op.both ∨ op=Op.erase

theorem Read.pin (h : Read x (controller op v)) :
    port x 6=(!(x 1)) ∧
    run x 272 1=apply op (x 1) (port x 7) ∧
    (∀ b, use x b=apply op (x 1) b) ∧
    Read (run x 272) v := by
  have z := h.next
  rw [show 272=264+8 by decide,run_add]
  exact ⟨z.data,z.run8.2,fun b => (z.set b).1,z.run8.1⟩

theorem Read.choice (h : Read x (controller op v)) (s : selective op) :
    enabled x ↔ x 1=true := by
  rw [enabled,h.pin.2.2.1,h.pin.2.2.1]
  rcases s with rfl|rfl|rfl|rfl <;> cases x 1 <;> decide

theorem Read.direct (h : Read x (controller op v)) (s : selective op) (b : Bool) :
    let y := assign x 1 b
    port y 6=(!b) ∧
    run y 272 1=apply op b (port y 7) ∧
    (∀ q, use y q=apply op b q) ∧
    (enabled y ↔ b=true) ∧ Read (run y 272) v := by
  have u := h.replace b
  have c : assign x 1 b 1=b := by simp [assign]
  obtain ⟨a,r,t,k⟩ := u.pin
  have d := u.choice s
  rw [c] at a r t d
  exact ⟨a,r,t,d,k⟩

variable {P : Program}

theorem live (h : Input x P.wire p) (n : Nat) :
    Read (run x (n*272+8)) (current P (n+1)).wire := by
  have z := continuing h n
  rw [(current P n).begin] at z
  rw [run_add,current]
  exact z.run8.1

theorem adaptive (h : Input x P.wire p) (n : Nat)
    (s : selective (current P (n+1)).op) :
    let u := run x (n*272+8)
    (enabled u ↔ result x n=true) ∧
    ∀ b : Bool, enabled (assign u 1 b) ↔ b=true := by
  have z := live h n
  rw [(current P (n+1)).begin] at z
  exact ⟨z.choice s,fun b => (z.direct s b).2.2.2.1⟩

theorem repeated (h : Input x P.wire p) (n : Nat)
    (s : (current P n).op=Op.nand ∨ (current P n).op=Op.imply) :
    prior x n=true ∨ prior x (n+1)=true := by
  rw [(computer h n).2,(computer h n).1]
  rcases s with e|e <;> rw [e] <;> cases prior x n <;> simp [apply]

end Rule30.Quad.Command
