import Rule30.BobbinLogicReturnCyclerTwinStreamTwist

/-! A binary branch can carry arbitrarily many updated banks into the
selected successor. The successor templates have the same arrangement
of bank and text sites. All text contents may differ. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
set_option Elab.async false
set_option maxRecDepth 16000

inductive Same : Template → Template → Prop
  | text (u v : Tape) : Same (.text u) (.text v)
  | copy : Same .copy .copy
  | append {a b c d} : Same a c → Same b d → Same (.append a b) (.append c d)

def mix : Template → Template → Cell
  | .text u,.text v => .fixed (panel (fun b => if b then v else u))
  | .copy,.copy => .live
  | .append a b,.append c d => .join (mix a c) (mix b d)
  | _,_ => .fixed []

theorem select {l r : Template} (h : Same l r) (b : Bool) (v : Word) :
    Sends (clock b) (material v (mix l r)) (clock b)
      (render (run v [b]) (if b then r else l)) := by
  induction h with
  | text u w =>
    have j := choose b (fun i => if i then w else u)
    cases b <;> exact j
  | copy => cases b <;> exact swap _ _
  | append _ _ il ir =>
    have j := il.join ir
    cases b <;> exact j

def close (x : Cell) : Template :=
  .append (program x) (.text (Drift.convert (flat 63) (flat 62++[0]) []))

theorem align (x : Cell) (v : Word) :
    turns ⟨0,render v (close x)⟩ 63=⟨0,material v x⟩ := by
  have l : (0::flat 62).length=(flat 63).length := rfl
  have r : (flat 63).length=(flat 62++[0]).length := rfl
  have j := ((Drift.realizes _ _ [] l).join (produce v x)).join (Drift.realizes _ _ [] r)
  rw [List.append_nil,List.nil_append] at j
  have k : Sends (0::flat 62) (render v (close x)) (flat 62++[0]) (material v x) := j
  have i := Scale.closes (p:=0) (q:=0) (a:=render v (close x)) (i:=0::flat 62)
    (by rw [k.1];rfl)
  rw [k.2] at i
  exact i

def branch (a : Digit) (l r : Template) := close (.join (mix l r) (trigger a))
def next (a : Digit) (v : Word) := run v [bit a v]
def which (a : Digit) (l r : Template) (v : Word) := if bit a v then r else l

theorem chooseNext {l r : Template} (h : Same l r) (a : Digit) (v : Word) :
    turns ⟨0,render v (branch a l r)⟩ 73=⟨0,render (next a v) (which a l r v)⟩ := by
  have j := (select h (bit a v) v).join (response a v)
  rw [List.append_nil] at j
  let x := Cell.join (mix l r) (trigger a)
  have k : Sends (clock (bit a v)) (material v x) (rest (bit a v)++[0])
      (render (next a v) (which a l r v)) := j
  have i := Scale.closes (p:=0) (q:=0) (a:=material v x) (i:=clock (bit a v))
    (by rw [k.1];rfl)
  rw [k.2,show (clock (bit a v)).length=10 by cases (bit a v) <;> rfl] at i
  rw [branch,show 73=63+10 from rfl,turns.add,align]
  exact i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
