import Rule30.TwinRelayPhysical

/-!
For every Boolean gate and fresh operand b the packet stores b, a
test for equality of the two truth-table entries, and one entry.
It never uses the incoming accumulator to prepare those fields.
-/
namespace Rule30.Twin.Loop
open RingScan

abbrev Gate := Bool → Bool → Bool

structure Item where
  op : Gate
  operand : Bool

def Item.reset (w : Item) := w.op false w.operand == w.op true w.operand
def Item.sign (w : Item) := w.op w.operand w.operand
def Item.encode (w : Item) : Instruction := .gate w.operand w.reset w.sign

theorem Item.action (w : Item) (u : Bool) : w.encode.act u=w.op u w.operand := by
  rcases w with ⟨f,b⟩
  cases b <;> cases u <;> simp only [encode,reset,sign,Instruction.act] <;>
    cases f false false <;> cases f true false <;> cases f false true <;>
    cases f true true <;> rfl

abbrev ListOfGates := Nat → Item

def compile (p : ListOfGates) : Script := fun k => (p k).encode

def foldGates (p : ListOfGates) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => (p k).op (foldGates p v k) (p k).operand

variable (p : ListOfGates) (v : Bool) (k : Nat)

theorem executes : eval (compile p) v k=foldGates p v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eval,ih,foldGates];exact (p k).action _

theorem reference_marks (h e s v : Bool) :
    let x := (Instruction.gate h e s).reference v
    passes x 1 (7+7)=h ∧ passes x 2 (7+7)=(!h) := by
  have a := unedited (fun _ => h) (fun _ => e) (fun _ => s) v (show 0<1 by decide)
  have b := a.2.2.1
  have c := a.2.2.2.2.1
  rw [date₁,observe _ _ _ _ (by unfold width index;omega)
    (by unfold width index;omega)] at b
  rw [date₂,observe _ _ _ _ (by unfold width index;omega)
    (by unfold width index;omega)] at c
  exact ⟨b,c⟩

theorem intervening (r : Nat) :
    atTime (input (compile p) v) (clock (3*k+r)) (address k+11)=
      passes (stage (compile p) v k) r (address k+11) := by
  have a := room k
  rw [clock_read _ _ _ (by unfold span at *;omega),passes_add]
  rfl

theorem marks :
    let b := (p k).operand
    let i := address k+11
    let x := input (compile p) v
    atTime x (tick k) i=(!b) ∧
    atTime x (clock (3*k+1)) i=b ∧
    atTime x (clock (3*k+2)) i=(!b) ∧
    atTime x (tick (k+1)) i=(foldGates p v k ^^ b) := by
  let w := p k
  have a := running (compile p) v k
  let u := eval (compile p) v k
  have q : track (stage (compile p) v k) (address k+4+8)=
      track (w.encode.reference u) (7+8) := by
    refine first_block (a.start.trans (w.encode.starts u).symm) 8 ?_
    intro j h
    exact (a.payload j (by omega)).trans (w.encode.cells u j (by omega)).symm
  have y := reference_marks w.operand w.reset w.sign u
  have z := (written (compile p) v k).2.1
  rw [executes] at z
  refine ⟨raw_program (compile p) v k 7 (by decide),?_,?_,z⟩
  · rw [intervening,marked_bit,show address k+11+1=address k+4+8 by omega,q]
    exact y.1
  rw [intervening,previous_bit,show address k+11+1=address k+4+8 by omega,q]
  exact y.2

theorem gates :
    view (compile p) v k (address k)=(!foldGates p v k) ∧
    view (compile p) v (k+1) (address k+45)=(p k).op (foldGates p v k) (p k).operand ∧
    view (compile p) v (k+1) (address (k+1))=
      (!view (compile p) v (k+1) (address k+45)) := by
  have z := written (compile p) v k
  rw [executes] at z
  rw [command_bit,executes]
  exact ⟨rfl,z.1,z.2.2⟩

theorem one_cell (b : Bool) :
    test (compile p) v k b (address k+45)=(p k).op b (p k).operand ∧
    test (compile p) v k b (address (k+1))=(!(p k).op b (p k).operand) := by
  rw [(feedback (compile p) v k b).1,(feedback (compile p) v k b).2.2]
  exact ⟨(p k).action _,congrArg Bool.not ((p k).action _)⟩

end Rule30.Twin.Loop
