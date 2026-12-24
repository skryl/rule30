import Rule30.CouplerStripeSelectReturnWall

/-! The ordinary write and the four-tick recovery both leave the requested passive word and a literal address at its eastern end. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

structure Dock (x y : Row) (i : Int) (b : Bool) : Prop where
  lower : Lower x y i
  command : Command x i b

variable {x y : Row} {i : Int} {r : Record} {b p : Bool} {n : Nat}

theorem Dock.ready (h : Dock x (Code.build y i r n) (port i n) b)
    (l : 0≤i) : Ready x i n r b := by
  refine ⟨?_,h.command⟩
  intro k u
  rw [h.lower _ (by omega) (by unfold port;omega),Code.cells]

theorem Dock.next (h : Dock x (Code.build y i r n) (port i n) b)
    (l : 0≤i) : Dock (right x (delay n)) y i (emit r b) := by
  refine ⟨?_,(h.ready l).contact.1⟩
  intro k u v
  rw [Code.cone h.lower _ _ u (by unfold port;omega),Code.produced,Code.pad,if_pos v]

theorem Exit.restart (a : Exit x i p)
    (l : Lower x (before y i) i) (w : y i=false) :
    Dock (right x 4) y (i+1) (!p) := by
  refine ⟨?_,a.command⟩
  intro k u v
  by_cases e : k=i
  · rw [e,a.zero,w]
  exact keep l a.quiet k u (by omega)

theorem resume (h : Dock x (Code.build (before y i) i second n) (port i n) true)
    (l : 0≤i) (w : y i=false) (q : Bool) (m : Window x (port i n) p q) :
    Dock (right x (delay n+4)) y (i+1) (!p) ∧
    Match (right x (delay n)) i (output second true) 7 ∧
    Trail.Tail (right x (delay n)) i true p := by
  have r := h.ready l
  have a := Trail.signal r m.1 m.2.1 m.2.2.1
  refine ⟨?_,r.write,a⟩
  rw [Switch.Register.add]
  exact (turn (pack r.write a)).restart (h.next l).lower w

end Rule30.WriteChain.Select.Return
