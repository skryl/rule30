import Rule30.BobbinLogicTailGuard

/-!
Use a true header before each bit and one false end marker. The two
control states implement one complete source call on framed stacks.
Their word equations mention neither stack's contents or length.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def mark (w : Word) : Word := w.flatMap fun b => [true,b]
def full (w : Word) := mark w ++ [false]
def pushed (w : Bool → Word) := fun b => (mark (w b).reverse).reverse

def board (c : Program) (x y : Word) :=
  loaded c (value (full x)) (value (full y.reverse))

theorem present (c : Program) (x y : Word) : (board c x y).ones ≠ [] := by
  have g : value (full x)>0 := by
    cases x with
    | nil => exact Nat.zero_lt_succ 2
    | cons b s =>
      change 5*value (b::full s)+1>0
      omega
  cases e : value (full x) with
  | zero => omega
  | succ n =>
    rw [board,loaded,e]
    exact List.cons_ne_nil _ _

theorem carry (x y : Word) : full (y++x).reverse = mark x.reverse ++ full y.reverse := by
  rw [List.reverse_append,full,mark,List.flatMap_append,List.append_assoc]
  rfl

structure Block where
  test : Program
  data : Program

def Valid (empty : Bool) (w : Bool → Word) (c : Block)
    (f : Bool → Program) (onEnd : Program) :=
  Guard empty c.test c.data onEnd ∧
  Works (cost (pushed w)) (count (pushed w)) (payload (pushed w)) c.data f

def prepare (empty : Bool) (w : Bool → Word) (f : Bool → Program) (onEnd : Program) : Block :=
  let d := encode (pushed w) f
  ⟨guard empty d onEnd,d⟩

theorem prepared (empty : Bool) (w : Bool → Word) (f : Bool → Program) (onEnd : Program) :
    Valid empty w (prepare empty w f onEnd) f onEnd :=
  ⟨checked empty (encode (pushed w) f) onEnd,ready (pushed w) f⟩

def span (w : Bool → Word) := 162+37*cost (pushed w)

variable {e : Bool} {w : Bool → Word} {c : Block} {f : Bool → Program} {v : Program}

theorem Valid.consume (h : Valid e w c f v) (b : Bool) (x y : Word) :
    turns (board c.test (b::x) y) (span w) = board (f b) x (y++w b) := by
  rw [span,show 162+37*cost (pushed w)=81+(81+37*cost (pushed w)) by omega,turns.add]
  have s := h.1.read (value (b::full x)) (value (full y.reverse))
  change turns (board c.test (b::x) y) 81=_ at s
  rw [s]
  have m := run h.2 b (value (full x)) (value (full y.reverse))
  rw [board,carry,append]
  simpa only [payload,count,pushed,List.reverse_reverse,List.length_reverse,value] using m

theorem Valid.flip (h : Valid false w c f v) (y : Word) :
    turns (board c.test [] y) 81 = board v y.reverse [] :=
  h.1.change (value (full y.reverse))

theorem Valid.halt (h : Valid true w c f v) :
    turns (board c.test [] []) 81 = ⟨3,[]⟩ := h.1.halt

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
