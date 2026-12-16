import Rule30.DoubleRelayBobbinTrackAddress

/-! The finite alphabet used inside the common substitution word.
A shadow belongs to the next real cell. It sees that cell's incoming
parity, but never changes it. A guard belongs to the final marker. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

inductive Sym (α : Type) where
  | junk | guard | last
  | shadow (x : α)
  | cell (lead : Bool) (x : α)
  deriving DecidableEq, Repr

variable {α : Type}

def live (l : Lane) : Bool := l != .stop && l != .rest

def ok (c : Controller α) (l : Lane) : Sym α → Bool
  | .junk => true
  | .guard | .last => l != .odd && l != .before
  | .shadow x | .cell _ x =>
    if c.kind x = .prefix then l != .before else l != .odd

def signal (c : Controller α) (l : Lane) (x : α) : Bool :=
  match c.kind x with
  | .prefix => decide (l = .odd) ^^ c.flag x
  | .broadcast => l == .before || l == .after
  | _ => false

def next (c : Controller α) (l : Lane) : Sym α → Lane
  | .cell lead x =>
    match c.kind x with
    | .halt => if lead then .rest else l
    | .localStep => l
    | .prefix => if c.flag x then (if l = .odd then .even else .odd) else l
    | .broadcast => if c.flag x then .after else l
  | _ => l

def mark (lead : Bool) : List α → List (Sym α)
  | [] => []
  | x::xs => .cell lead x :: xs.map (.cell false)

def parts (c : Controller α) (l : Lane) : Sym α → Sym α × List (Sym α)
  | .junk => (.guard,[.guard])
  | .guard => (.guard,[.guard])
  | .last => (.guard,[.last])
  | .shadow x =>
    let y := (c.output (signal c l x) x).headD x
    (.shadow y,[.shadow y])
  | .cell lead x =>
    match c.output (signal c l x) x with
    | [] => (.guard,[.guard])
    | y::ys => (.shadow y,mark lead (y::ys))

abbrev Extra (α : Type) := Lane → Sym α → Nat

def expand (c : Controller α) (ex : Extra α) (l : Lane) (s : Sym α) : List (Sym α) :=
  let q := parts c l s
  let g := List.replicate (ex l s) Sym.junk
  match s with
  | .junk => g
  | _ => q.1 :: (g ++ q.2)

def width (c : Controller α) (B : Nat) : Sym α → Nat
  | .junk => 0
  | .guard | .shadow _ => 16*B
  | .last => 18*B
  | .cell lead x =>
    16*B + match c.kind x with
    | .halt => if lead then B/2 else 0
    | .localStep => 0
    | .prefix => if c.flag x then 4*B else 0
    | .broadcast => if c.flag x then 2*B else 0

def legal (c : Controller α) (l : Lane) : Sym α → Prop
  | .last => False
  | .cell lead x =>
    match c.kind x with
    | .halt => l = (if lead then .stop else .rest)
    | .localStep => l = .even
    | .prefix => l = .even ∨ l = .odd
    | .broadcast => l = .before ∨ (c.flag x = false ∧ (l = .even ∨ l = .after))
  | s => ok c l s = true

inductive Packed : Bool → List α → List (Sym α) → Prop where
  | done : Packed false [] [.last]
  | guard {v} : Packed false [] v → Packed false [] (.guard::v)
  | junk {b w v} : Packed b w v → Packed b w (.junk::v)
  | shadow {b x w v} : Packed b (x::w) v → Packed b (x::w) (.shadow x::v)
  | cell {b x w v} : Packed false w v → Packed b (x::w) (.cell b x::v)

inductive Trace (c : Controller α) (ex : Extra α) :
    Lane → List (Sym α) → List (Sym α) → Prop where
  | last {l} : (l = .even ∨ l = .after ∨ l = .rest) →
      Trace c ex l [.last] (expand c ex l .last)
  | cons {l s v t} : legal c l s → Trace c ex (next c l s) v t →
      Trace c ex l (s::v) (expand c ex l s ++ t)

def entry (c : Controller α) (w : List α) : Lane :=
  match kind c w with
  | .halt => .stop
  | .broadcast => if w.any c.flag then .before else .even
  | _ => .even

end Rule30.DoubleRelay.Bobbin.Track
