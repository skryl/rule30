import Rule30.DoubleRelayBobbinScriptTypes
import Rule30.DoubleRelayBobbinTrackScript
import Rule30.DoubleRelayBobbinTrackTwinBank

/-! Twenty-seven letters per program label suffice for a rewindable finite script and three counters. The original and current script bits travel together. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

inductive Item where
  | reg (a : Option Axis)
  | bit (right raw current : Bool)
  deriving DecidableEq, Repr

inductive Cell (Q : Type) where
  | plain (q : Q) (a : Item)
  | seam (q : Q)
  | held (q : Q) (a : Item)
  | report (q : Q) (b : Bool)
  deriving DecidableEq, Repr

abbrev Bank := List Item
variable {Q : Type}

def mode : Instr Q → Kind
  | .read _ _ | .dec _ _ _ => .prefix
  | .rewind _ | .inc _ _ => .localStep
  | .halt => .halt

def select : Instr Q → Option Axis
  | .inc a _ | .dec a _ _ => some a
  | _ => none

def dest (q : Q) (b : Bool) : Instr Q → Q
  | .read y n => if b then y else n
  | .rewind u | .inc _ u => u
  | .dec _ n z => if b then z else n
  | .halt => q

def hit : Option Axis → Item → Bool
  | some d,.reg x => decide (x=some d)
  | none,.bit _ _ b => b
  | _,_ => false

def duplicate (d : Axis) (a : Item) := if hit (some d) a then [a,a] else [a]
def restore : Item → Item
  | .bit side raw _ => .bit side raw raw
  | a => a

def change : Instr Q → Item → List Item
  | .inc d _,a => duplicate d a
  | .rewind _,a => [restore a]
  | _,a => [a]

/-- The current phase includes the input bit. A script read stores
the exclusive prefix, a decrement keeps only odd selected cells. -/
def sift (d : Option Axis) (q : Bool) (a : Item) : Item :=
  match d,a with
  | some _,_ => if hit d a && !q then .reg none else a
  | none,.bit side raw b => .bit side raw (q ^^ b)
  | _,_ => a

def adjust (d : Option Axis) (b : Bool) : Item → Item
  | .bit true raw t => .bit true raw (if d.isSome then t else b ^^ t)
  | a => a

def repair : Option Axis → Bool → Bank
  | some d,true => [.reg (some d)]
  | _,_ => []

def action (p : Program Q) : Cell Q → Kind
  | .plain q _ | .seam q => mode (p q)
  | .held _ _ | .report _ _ => .broadcast

def flag (p : Program Q) : Cell Q → Bool
  | .plain q a => hit (select (p q)) a
  | .report _ b => b
  | _ => false

def out (p : Program Q) (b : Bool) : Cell Q → List (Cell Q)
  | .plain q a =>
    if mode (p q)=.prefix then [.held q (sift (select (p q)) b a)]
    else (change (p q) a).map (.plain (dest q false (p q)))
  | .seam q =>
    if mode (p q)=.prefix then [.report q b] else [.seam (dest q false (p q))]
  | .held q a => [.plain (dest q b (p q)) (adjust (select (p q)) b a)]
  | .report q _ =>
    let r := dest q b (p q)
    .seam r :: (repair (select (p q)) b).map (.plain r)

def controller (p : Program Q) : Controller (Cell Q) := ⟨action p,flag p,out p⟩

theorem nonempty (p : Program Q) (x : Cell Q) (b : Bool)
    (_h : (controller p).kind x≠.halt) : (controller p).output b x≠[] := by
  cases x with
  | plain q a => cases h : p q <;> simp [controller,out,h,change,mode,duplicate] <;>
      split <;> simp
  | _ => simp [controller,out] <;> split <;> simp

theorem small (p : Program Q) (x : Cell Q) (b : Bool) :
    ((controller p).output b x).length≤2 := by
  cases x with
  | plain q a => cases h : p q <;> simp [controller,out,h,change,mode,duplicate] <;>
      split <;> simp
  | report q t => cases h : select (p q) <;> cases b <;> simp [controller,out,h,repair]
  | _ => simp [controller,out] <;> split <;> simp

end Rule30.DoubleRelay.Bobbin.Script.Deck
