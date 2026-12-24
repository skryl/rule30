import Rule30.CouplerStripeSelectGateProgram

/-! The chosen Boolean function is evaluated on two raw sites of the preceding write. A following write uses the answer, with arbitrary prior commands and an intact continuation. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def elapsed : List Op → Nat
  | [] => 0
  | a::xs => ticks a+elapsed xs

def follow : List Op → Bool → Bool
  | [],b => b
  | a::xs,b => follow xs (result a b)

theorem route {x : Row} (xs ys : List Op) (b : Bool) (h : Has x (xs++ys) b) :
    Has (right x (elapsed xs)) ys (follow xs b) := by
  induction xs generalizing x b with
  | nil =>
    rw [elapsed,Switch.Register.start,follow]
    exact h
  | cons a xs ih =>
    rw [elapsed,Switch.Register.add,follow]
    exact ih _ (step h)

theorem run (xs ys : List Op) (b : Bool) :
    Has (right (seed (xs++ys) b) (elapsed xs)) ys (follow xs b) :=
  route xs ys b (loaded _ _)

theorem wire (xs ys : List Op) (n m : Nat) (r : Record) (f : Table) (b : Bool) :
    let x := seed (xs++ .combine n m r f::ys) b
    let t := elapsed xs
    let u := t+delay n
    let i := size ys
    let j := port i m
    let a := f (right x u j) (right x u (j+2))
    Action x t j n r (follow xs b) ∧
    Has (right x (u+(delay m+4))) ys a := by
  dsimp only
  have h := run xs (.combine n m r f::ys) b
  have v := step h
  rw [ticks,result,←Switch.Register.add,←Nat.add_assoc] at v
  rw [Has,tape,size] at h
  have l := positive ys
  have e := (h.ready (by unfold port;omega)).act
  rw [e.command.1,e.memory.1]
  exact ⟨e,v⟩

theorem decideNext (xs ys : List Op) (n m l : Nat) (r s : Record) (f : Table) (b : Bool) :
    let x := seed (xs++ .combine n m r f:: .put l s::ys) b
    let u := elapsed xs+delay n
    let v := u+(delay m+4)
    let j := port (port (size ys) l) m
    let a := f (right x u j) (right x u (j+2))
    right x v (port (size ys) l)=a ∧
    (right x (v+delay l) (size ys+2) ^^ right x v (size ys+2))=a ∧
    (right x (v+delay l) (size ys+5) ^^ right x v (size ys+5))=(!a) ∧
    Has (right x (v+delay l)) ys (emit s a) := by
  dsimp only
  have h := (wire xs (.put l s::ys) n m r f b).2
  have w := step h
  rw [←Switch.Register.add] at w
  rw [Has,tape,size] at h
  have p := positive ys
  have a := (h.ready (by omega)).act
  exact ⟨h.command.1,a.changes.1,a.changes.2,w⟩

end Rule30.WriteChain.Select.Gate
