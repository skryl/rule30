import Rule30.DoubleRelayBobbinWeaveModel

namespace Rule30.DoubleRelay.Bobbin.Track

open HiddenTile.Ivy.Fifo (Word)

inductive Kind where
  | halt | localStep | «prefix» | broadcast
  deriving DecidableEq, Repr

structure Controller (α : Type) where
  kind : α → Kind
  flag : α → Bool
  output : Bool → α → List α

variable {α : Type}

def kind (c : Controller α) (w : List α) : Kind :=
  match w with
  | [] => .halt
  | x::_ => c.kind x

def count (c : Controller α) (w : List α) := (w.filter c.flag).length

def Ready (c : Controller α) (w : List α) : Prop :=
  w ≠ [] ∧ (∀ x ∈ w, c.kind x = kind c w) ∧
    (kind c w = .prefix → count c w % 2 = 0) ∧
    (kind c w = .broadcast → count c w ≤ 1)

def sweep (c : Controller α) (b : Bool) : List α → List α
  | [] => []
  | x::xs =>
    let t := b ^^ c.flag x
    c.output t x ++ sweep c t xs

def step (c : Controller α) (w : List α) : List α :=
  match kind c w with
  | .halt => []
  | .localStep => w.flatMap (c.output false)
  | .prefix => sweep c false w
  | .broadcast => w.flatMap (c.output (w.any c.flag))

end Rule30.DoubleRelay.Bobbin.Track
