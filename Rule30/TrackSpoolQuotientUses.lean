import Rule30.TrackSpoolQuotientAlarm

/-! Applications of a single physical order. -/
namespace Rule30.TrackSpool.Quotient
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

namespace Prime
variable {Q : Type}

def machine (p : Q → Two.Instr Q) (i : Q) (w : Tape) :=
  let u := instruction p i
  board (divisor u (small p i)) u.a w (halt (Two.Prime.program p) u)

/-- One ordinary instruction on an arbitrary prime-packed marker array.
Both the branch pin and every output marker are raw cells. -/
theorem physical (p : Q → Two.Instr Q) (c : Two.Config Q) (w : Tape)
    (h : w.count true=Two.Prime.pack c.x c.y) :
    let u := instruction p c.pc
    let x := machine p c.pc w
    let n := w.length
    (u.exit (!(no x u.a n)),(bitmap x u.a n).count true)=Two.Prime.encode (Two.step p c) ∧
    (∀t,detector.fires (run x t) ↔
      t=Dock.date (time u.a n) ∧ Two.stopped p (Two.step p c)) := by
  have g := one (Two.Prime.program p) (instruction p c.pc) (small p c.pc) w
  dsimp only at g
  rw [h,next] at g
  exact ⟨g.1,fun t => (g.2 t).trans (and_congr_right fun _ => Two.Prime.legal p _)⟩

end Prime

namespace Copy
open DoubleRelay.Bobbin.Universal

def machine (w : Tape) := board 6 14 w (halt interpreter order)

/-- In the fixed interpreter table the work at the first quotient
boundary is unbounded in the input population. This includes every
internal decrement, save, transfer and return to an order entry. -/
theorem physical (w : Tape) :
    let x := machine w
    let n := w.count true
    let c := (⟨entry,n,0⟩ : Two.Config (Fin DoubleRelay.Bobbin.Universal.size))
    n+2≤order.cost n ∧
      iterateSource (Two.step program) c (order.cost n)=
        Two.Quotient.initial alphabet interpreter
          (order.exit (!(no x 14 w.length)),(bitmap x 14 w.length).count true) ∧
      ∀t,¬detector.fires (run x t) := by
  obtain ⟨a,b⟩ := one interpreter order (by decide) w
  obtain ⟨l,g⟩ := action w
  have v := Quotient.order order (by decide) w
  refine ⟨l,g.trans (congrArg (Two.Quotient.initial alphabet interpreter)
      (v.trans a.symm)),?_⟩
  intro t h
  have e := (b t).mp h
  have s := e.2
  rw [←v] at s
  simp only [Two.Quotient.done,label,Two.Quotient.Order.exit,order] at s
  split at s <;> contradiction

end Copy
end Rule30.TrackSpool.Quotient
