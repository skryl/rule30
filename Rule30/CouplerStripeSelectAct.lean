import Rule30.CouplerStripeSelectPath

/-! One fixed moving marker suffices at a receiving block.
The old bit or the freshly rewritten bit becomes the next address
without any decoder between contacts. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

structure Action (x : Row) (t : Nat) (i : Int) (n : Nat) (r : Record) (b : Bool) : Prop where
  sender : Command (right x t) (port i n) b
  prior : Window (right x t) i r.p r.q
  quiet : ∀u,u<delay n-5 → right x (t+u) (i+11)=false
  arrival : right x (t+(delay n-5)) (i+11)=true
  address : right x (t+(delay n-5)) (i+10)=(!b)
  command : Command (right x (t+delay n)) i (emit r b)
  memory : Window (right x (t+delay n)) i (left r b) (other r b)

variable {x : Row} {i : Int} {n t : Nat} {r : Record} {b : Bool}

theorem Ready.act (h : Ready (right x t) i n r b) : Action x t i n r b := by
  obtain ⟨d,e,f⟩ := h.first
  obtain ⟨u,v⟩ := h.contact
  refine ⟨h.command,h.loaded.literal,?_,?_,?_,?_,?_⟩
  · intro k l
    rw [Switch.Register.add]
    exact d _ l
  · rw [Switch.Register.add];exact e
  · rw [Switch.Register.add];exact f
  · rw [Switch.Register.add];exact u
  rw [Switch.Register.add];exact v

theorem Action.changes (h : Action x t i n r b) :
    (right x (t+delay n) (i+2) ^^ right x t (i+2))=b ∧
    (right x (t+delay n) (i+5) ^^ right x t (i+5))=(!b) := by
  rw [h.prior.1,h.prior.2.2.2.1,h.memory.1,h.memory.2.2.2.1,left,other]
  cases r.p <;> cases r.q <;> cases b <;> decide

theorem Action.reuse (h : Action x t i n r b) (e : r.fresh=true) :
    right x (t+delay n) i=right x (t+delay n) (if b then i+2 else i+5) :=
  point _ _ _ _ _ h.command h.memory e

theorem atStage (z : List Bool) (xs : List Record) (r : Record) (ys : List Record)
    (b : Bool) :
    Action (seed z (xs++r::ys) b) (elapsed z xs (r::ys)) ↑(size z ys)
      (stage z ys) r (follow xs b) :=
  (route z xs (r::ys) b (start z _ _)).1.ready.act

theorem Ready.feed {z : List Bool} {ys : List Record}
    (h : Ready (right x t) ↑(size z ys) (stage z ys) r b)
    (e : r.fresh=true) :
    right x (t+ticks z ys) (↑(size z ys))=
      right x (t+ticks z ys) (if b then ↑(size z ys)+2 else ↑(size z ys)+5) :=
  h.act.reuse e

end Rule30.WriteChain.Select
