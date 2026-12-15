import Rule30.DoubleLiveRouteMuxCore

/-!
Compile every Boolean function of two threshold bits to one
multiplexer. The four inputs are constants or single-operand
literals. The wiring depends only on the instruction table.
-/
namespace Rule30.Two.Grid.Mux
open Ray (Label State)
open Triple (Program bitAt)

inductive Wire
  | const (value : Bool)
  | first (sense : Bool)
  | second (sense : Bool)
  deriving DecidableEq

def Wire.read (x y : Bool) : Wire → Bool
  | .const a => a
  | .first a => x == a
  | .second b => y == b

def Wire.unary (a b : Bool) : Wire :=
  if a=b then .const a else .second b

theorem Wire.separate (w : Wire) :
    (∀ x y y', w.read x y=w.read x y') ∨ (∀ x x' y, w.read x y=w.read x' y) := by
  cases w
  · exact .inl (fun _ _ _ => rfl)
  · exact .inl (fun _ _ _ => rfl)
  exact .inr (fun _ _ _ => rfl)

structure Circuit where
  x : Wire
  y : Wire
  yes : Wire
  no : Wire
  deriving DecidableEq

def Circuit.read (c : Circuit) (x y : Bool) : Cell :=
  ⟨c.x.read x y,c.y.read x y,c.yes.read x y,c.no.read x y⟩

/-- Truth table order is 00, 10, 01, 11. A single exceptional
case uses two actual literals and two constant branch values.
Only parity and its complement need a duplicated operand. -/
def synth (a b c d : Bool) : Circuit :=
  if a=b ∧ b=c then ⟨.first true,.second true,.const d,.const a⟩
  else if a=b ∧ b=d then ⟨.first false,.second true,.const c,.const a⟩
  else if a=c ∧ c=d then ⟨.first true,.second false,.const b,.const a⟩
  else if b=c ∧ c=d then ⟨.first false,.second false,.const a,.const b⟩
  else if a=c ∧ b=d then ⟨.first true,.const true,.const b,.const a⟩
  else if a=b ∧ c=d then ⟨.const true,.second true,.const c,.const a⟩
  else ⟨.first true,.const true,.unary b d,.unary a c⟩

theorem correct : ∀ a b c d x y : Bool,
    ((synth a b c d).read x y).out=(if y then (if x then d else c) else (if x then b else a)) := by
  decide +kernel

def compile (f : Bool → Bool → Bool) :=
  synth (f false false) (f true false) (f false true) (f true true)

theorem compile_eq (f : Bool → Bool → Bool) (x y : Bool) :
    ((compile f).read x y).out=f x y := by
  rw [compile,correct]
  cases x <;> cases y <;> rfl

variable {m : Nat}

def circuit (p : Program m) (q : Label m) (j : Nat) :=
  compile (fun x y => bitAt p q x y j)

theorem circuit_out (p : Program m) (q : Label m) (j : Nat) (x y : Bool) :
    ((circuit p q j).read x y).out=bitAt p q x y j :=
  compile_eq _ _ _

theorem joint (p q : Bool) :
    synth q q q p=⟨.first true,.second true,.const p,.const q⟩ := by
  simp [synth]

end Rule30.Two.Grid.Mux
