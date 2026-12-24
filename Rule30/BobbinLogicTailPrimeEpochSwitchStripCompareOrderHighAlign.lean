import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighGate

/-! The comparison register eventually supplies the full field on
every orbit. The compiler need not know when the low pair is zero. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (ray)

private theorem lookup {x : Row} {i : Int} {w : List Bool} {k : Nat} {u : Bool}
    (g : Latch.covers x i w) (h : w[k]?=some u) : x (i+↑k)=u := by
  induction k generalizing w i with
  | zero =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have a : b=u := Option.some.inj h
      rw [Int.natCast_zero,Int.add_zero]
      exact g.1.trans a
  | succ k ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [show i+↑(k+1:Nat)=i+1+↑k by omega]
      exact ih g.2 h

theorem low {x : Row} (h : Latch.ready x false false) : Exact x source := by
  have f : ∀i : Fin 17,(Latch.data false false)[i.val]?=some (source.word.testBit i.val) :=
    by decide +kernel
  intro k l
  rw [Int.add_comm]
  exact lookup h.2 (f ⟨k,l⟩)

def wait (q s : Bool) := if q then (if s then 1 else 3) else (if s then 2 else 0)

theorem zero (q s : Bool) :
    wait q s≤3 ∧ Latch.state q s (wait q s)=(false,false) := by decide +revert +kernel

theorem begin {x : Row} {q s : Bool} (h : Latch.ready x q s) :
    Latch.ready (Wake.view x (wait q s)) false false := by
  have g := Latch.forever h (wait q s)
  rw [(zero q s).2] at g
  exact g

theorem origin {x : Row} (h : Latch.ready x false false) :
    valid (Wake.view x 108) [] false ∧ Exact (Wake.view x 108) field := by
  have f := endless h.1 108
  rw [show flip false 108=false by decide] at f
  exact ⟨f,grow.use h.1 (low h)⟩

def delay (q s : Bool) := wait q s+108

theorem generated {x : Row} {q s : Bool} (h : Latch.ready x q s) :
    let y := Wake.view x (delay q s)
    valid y [] false ∧ Exact y field ∧
      Exact (Wake.view y 4) (shape (entry (answer y))) := by
  have f := origin (begin h)
  rw [Wake.plus] at f
  exact ⟨f.1,f.2,evaluate f.1 f.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
