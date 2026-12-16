import Rule30.PentaTempo
import Rule30.PentaTwinShape

/-! Fixed costs per paired input symbol, in actual binary commands. -/
namespace Rule30.Penta.Tempo
open HiddenTile.Ivy.Fifo (Word line)

structure Shape {α : Type} (c : Controller α) (mark : α → Bool) where
  P : Tape
  F : Nat
  A : Nat
  tape : List α → Tape
  width : ∀ u, (tape u).length=F*u.length
  positive : 7≤A
  plain : ∀ {h : Nat} {u v : List α} {w : Word} {B : Nat}, 0<h →
    Twin.Plain c h u v → Here P w 0 (tape u) B →
    Here P w 0 (tape v) (B+A*h) ∧
    (line (Binary.source P) w (B+A*h-7)).head?=some ((v.getLast?.map mark).getD false)
  global : ∀ {h : Nat} {u v : List α} {w : Word} {B : Nat}, 0<h →
    Twin.Global c h u v → Here P w 0 (tape u) B →
    Here P w 0 (tape v) (B+A*(2*h))

end Rule30.Penta.Tempo
