import Rule30.CouplerStripeSelectBankVoteDepthResult

/-! Follow a source B bracketed by target A and guard C.
When C is high both data cells invert. When C is low the
new target is A XOR B and the old source updates the next guard. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def Hold (x : Row) (i : Int) (t d : Nat) :=
  ∀u : Nat,u<d → right x (t+u) (i+1)=true

structure First (x : Row) (i : Int) (t d : Nat) : Prop where
  waiting : Hold x i t d
  openAt : right x (t+d) (i+1)=false

def endAt (t d : Nat) := t+d+1

variable {x : Row} {i : Int} {t d v : Nat}

theorem target (x : Row) (i : Int) (t : Nat) :
    right x (t+1) (i-1)=(right x t (i-1) ^^ (right x t i || right x t (i+1))) := by
  rw [Switch.Register.advance,Int.sub_add_cancel,show i-1+2=i+1 by omega]

theorem high (e : right x t (i+1)=true) :
    right x (t+1) (i-1)=(!right x t (i-1)) ∧ right x (t+1) i=(!right x t i) := by
  rw [target,Switch.Register.advance x t i,e]
  simp

theorem low (e : right x t (i+1)=false) :
    right x (t+1) (i-1)=(right x t (i-1) ^^ right x t i) ∧
    right x (t+1) i=(right x t i ^^ right x t (i+2)) := by
  rw [target,Switch.Register.advance x t i,e]
  simp

theorem same {b : Nat} (h : First x i t d) (g : First x i t b) : d=b := by
  by_cases u : d<b
  · have := g.waiting _ u
    rw [h.openAt] at this
    contradiction
  by_cases u : b<d
  · have := h.waiting _ u
    rw [g.openAt] at this
    contradiction
  omega

theorem immediate (h : First x i t d) : d=0 ↔ right x t (i+1)=false := by
  constructor
  · intro l
    subst d
    exact h.openAt
  intro e
  exact same h ⟨fun _ z => False.elim (by omega),e⟩

theorem delay (h : Hold x i t d) (l : v≤d) :
    right x (t+v) (i-1)=Depth.bit (right x t (i-1)) v ∧
    right x (t+v) i=Depth.bit (right x t i) v := by
  induction v with
  | zero => simp [Depth.bit,Depth.odd]
  | succ v ih =>
    obtain ⟨u,z⟩ := ih (by omega)
    obtain ⟨a,b⟩ := high (h v (by omega))
    rw [←Nat.add_assoc,a,b,u,z,Depth.nextBit,Depth.nextBit]
    exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.Flow
