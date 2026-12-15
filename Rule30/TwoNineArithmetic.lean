import Rule30.TwoNinePort
import Rule30.TwoNineSwitch

/-!
Two live trits and a common 43-turn clock for thirteen operations
in both orientations. A test can update the other trit or trigger
a simultaneous transfer. Each resulting pair uses the same port.
-/
namespace Rule30.Two.Feedback.Nine.Pair
set_option Elab.async false

inductive Op where
  | idle | inc | sub | dec | branch | move | ifZero | ifNonzero
  | carry | carryOne | swap | packed | fill
  deriving DecidableEq, Repr

structure Instr where
  op : Op
  y : Bool
  deriving DecidableEq, Repr

def sum (a b : Trit) (c : Bool) : Trit × Trit :=
  let v := a.val+b.val+c.toNat
  (⟨v%3,by omega⟩,⟨v/3,by have : c.toNat≤1 := by cases c <;> decide
                          omega⟩)

def update (op : Op) (a b : Trit) : Trit × Trit :=
  match op with
  | .idle => (a,b)
  | .inc => (a+1,b)
  | .sub => (a+2,b)
  | .dec => (if a=0 then 0 else a+2,b)
  | .branch => if a=0 then (0,b+1) else (a+2,b)
  | .move => if a=0 then (0,b) else (a+2,b+1)
  | .ifZero => (a,if a=0 then b+1 else b)
  | .ifNonzero => (a,if a=0 then b else b+1)
  | .carry => sum a b false
  | .carryOne => sum a b true
  | .swap => (b,a)
  | .packed => (a+1,if a=2 then b+1 else b)
  | .fill => (a,a)

def Instr.step (u : Instr) (a b : Trit) :=
  if u.y then (update u.op b a).swap else update u.op a b

def Op.plans : Op → Nat × Nat
  | .idle => (0x4044104104405, 0x4044104104405)
  | .inc => (0x5404440401044, 0x5045011041004)
  | .sub => (0x414044015000000, 0x51110501445)
  | .dec => (0x108008140f34, 0x40902541220)
  | .branch => (0x15d000130cf, 0x63012343003)
  | .move => (0x1244004dc8c, 0x413c30101c01)
  | .ifZero => (0x4540444100140, 0x5414044014004)
  | .ifNonzero => (0x5441050010101, 0x5441410044004)
  | .carry => (0x403e402340c, 0x427700f40c)
  | .carryOne => (0x1ccc34087c, 0x781022c50c)
  | .swap => (0x4401001001004400, 0x4401001001004400)
  | .packed => (0x50054545011, 0x4440404454010)
  | .fill => (0x48ac23260, 0x48a3038230)

def Instr.keys (u : Instr) := Switch.decode (if u.y then u.op.plans.2 else u.op.plans.1) 43
def Instr.device (u : Instr) := Device.keys u.keys

set_option maxHeartbeats 12000000 in
private theorem checked (u : Instr) :
    Nine.cost u.keys=43 ∧ ∀ x y : Trit, eval u.keys (Port.state x y)=
      Port.state (u.step x y).1 (u.step x y).2 := by
  rcases u with ⟨o,m⟩
  cases o <;> decide +revert +kernel

theorem Instr.cost (u : Instr) : u.device.cost=43 :=
  (Device.keys_law _).1.trans (checked u).1

theorem Instr.action (u : Instr) (x y : Trit) :
    u.device.action (Port.state x y)=Port.state (u.step x y).1 (u.step x y).2 := by
  rw [device,(Device.keys_law _).2]
  exact (checked u).2 x y

theorem Instr.execute {x y : Trit} {u : Instr} {r z : Row}
    (h : u.device.Live r z (Port.state x y)) :
    Held (Recurrent.frame r 43) z (Port.state (u.step x y).1 (u.step x y).2) := by
  have a := u.device.run h
  rwa [u.action,show u.device.tape.length=43 from u.cost] at a

theorem sum_value (a b : Trit) (c : Bool) :
    (sum a b c).1.val+3*(sum a b c).2.val=a.val+b.val+c.toNat := by
  simp only [sum]
  omega

theorem exactly (a b : Trit) :
    (update .move a b).1.val=a.val-1 ∧
    (update .move a b).2.val=(b.val+(if a=0 then 0 else 1))%3 :=
  by decide +revert +kernel

end Rule30.Two.Feedback.Nine.Pair
