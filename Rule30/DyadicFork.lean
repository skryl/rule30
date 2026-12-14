import Rule30.DyadicChain

/-!
Hold every higher ray fixed and select any triple at a gate by a
dyadic launch displacement. If the gate has a predecessor, changing
the first operand comes from changing the predecessor's old target.
The two other inputs of the predecessor stay fixed.
-/
namespace Rule30.Dyadic.Tower
open Diagonal.Packets
open Ground (right)
variable (c : Tower)

def triple (a b z : Bool) := set (input a b) 2 z

def pick (m i : Nat) (a b z : Bool) :=
  (c.focus (m+start i) (2*i)).sequence.dial (triple a b z) 3

def launch (m i : Nat) (a b z : Bool) := m+2^(2*i)*c.pick m i a b z

theorem short (m i : Nat) (a b z : Bool) : c.pick m i a b z<8 :=
  (c.focus _ _).sequence.small _ 3

theorem fixed (m i : Nat) (a b z : Bool) :
    Above (c.state (c.launch m i a b z)) (c.state m) (c.loc (2*i)) :=
  c.repeats _ _ _

theorem chosen (m i : Nat) (a b z : Bool) :
    let l := c.launch m i a b z
    c.first l i=a ∧ c.second l i=b ∧ c.old l i=z ∧
      c.first l (i+1)=(c.opcode m i).apply a b z := by
  let k := c.pick m i a b z
  let l := c.launch m i a b z
  let s := c.focus (m+start i) (2*i)
  have h : Same 3 (s.digits (s.state k)) (triple a b z) := s.sequence.sees _ _
  have e : s.state k=c.atGate l i := by
    rw [atGate,show l+start i=m+start i+2^(2*i)*k by unfold l k launch;omega]
    exact c.focused _ _ _
  rw [e] at h
  have f : c.first l i=a := h 0 (by decide)
  have g : c.second l i=b := h 1 (by decide)
  have t : c.old l i=z := h 2 (by decide)
  refine ⟨f,g,t,?_⟩
  have j := c.group m i k
  change c.first l (i+1)=(c.opcode m i).apply (c.first l i) (c.second l i) (c.old l i) at j
  rwa [f,g,t] at j

/-- The preceding update's actual toggle, known from two observations
at a fixed ray. It is independent of the old target entered below. -/
def change (m i : Nat) := c.old m i ^^ c.first m (i+1)

def pair (m i : Nat) (w b z : Bool) :=
  c.launch m (i+1) (w ^^ c.change m i) b z

theorem preserved (m i : Nat) (w b z : Bool) (t : Nat) :
    Above (right (c.state (c.pair m i w b z)) t)
      (right (c.state m) t) (c.loc (2*i+2)) := by
  rw [show 2*i+2=2*(i+1) by omega]
  exact (c.fixed _ _ _ _ _).future t

theorem before (m i : Nat) (w b z : Bool) :
    let l := c.pair m i w b z
    c.first l i=c.first m i ∧ c.second l i=c.second m i ∧ c.old l i=w := by
  let l := c.pair m i w b z
  have h : Above (c.atGate l i) (c.atGate m i) (c.loc (2*i+2)) := by
    rw [atGate,atGate,← c.step,← c.step]
    exact c.preserved _ _ _ _ _ _
  have e := h.drive (c.period (2*i))
  rw [c.feed,c.feed] at e
  have a : c.first l (i+1)=(w ^^ c.change m i) :=
    (c.chosen m (i+1) _ _ _).1
  rw [a,change] at e
  refine ⟨h _ (c.order (by omega)),h _ (c.order (by omega)),?_⟩
  exact (show ∀ u v k j : Bool, (u ^^ (v ^^ k) ^^ j)=(k ^^ v) → j=u
    by decide) _ _ _ _ e

theorem after (m i : Nat) (w b z : Bool) :
    let l := c.pair m i w b z
    c.first l (i+1)=(w ^^ c.change m i) ∧
    c.second l (i+1)=b ∧ c.old l (i+1)=z ∧
    c.first l (i+2)=(c.opcode m (i+1)).apply (w ^^ c.change m i) b z :=
  c.chosen m (i+1) _ _ _

/-- Changing the preceding target w alone among the five scheduled
inputs changes the next write if and only if b has the active polarity. -/
theorem steers (m i : Nat) (w b z : Bool) :
    (c.first (c.pair m i w b z) (i+2) ^^ c.first (c.pair m i (!w) b z) (i+2)) =
      (b ^^ (c.opcode m (i+1)).y) := by
  rw [(c.after _ _ _ _ _).2.2.2,(c.after _ _ _ _ _).2.2.2,
    show ((!w) ^^ c.change m i)=(!(w ^^ c.change m i)) by
      cases w <;> cases c.change m i <;> rfl,Mask.active]

theorem nonlinear (m i : Nat) (w b z : Bool) :
    let result := fun u v => c.first (c.pair m i u v z) (i+2)
    (result w b ^^ result (!w) b ^^ (result w (!b) ^^ result (!w) (!b)))=true := by
  dsimp only
  rw [c.steers,c.steers]
  cases b <;> cases (c.opcode m (i+1)).y <;> rfl

end Rule30.Dyadic.Tower
