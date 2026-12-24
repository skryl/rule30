import Rule30.CouplerStripeSelectReturnTape

/-! The actual P bit behind a constant address determines which record changes at the next ordinary write. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

def elapsed : List Op → Nat
  | [] => 0
  | a::xs => ticks a+elapsed xs

def follow : List Op → Bool → Bool
  | [],b => b
  | a::xs,b => follow xs (result a b)

theorem route {x : Row} (xs ys : List Op) (b : Bool) (h : start x (xs++ys) b) :
    start (right x (elapsed xs)) ys (follow xs b) := by
  induction xs generalizing x b with
  | nil =>
    rw [elapsed,Switch.Register.start,follow]
    exact h
  | cons a xs ih =>
    rw [elapsed,Switch.Register.add,follow]
    exact ih _ (step h)

theorem outputAt (xs ys : List Op) (b : Bool) :
    Command (right (seed (xs++ys) b) (elapsed xs)) (size ys) (follow xs b) :=
  (route xs ys b (loaded _ _)).command

theorem recall (xs ys : List Op) (n m : Nat) (p b : Bool) :
    let x := seed (xs++ .recall n m p::ys) b
    let u := elapsed xs+delay n
    let v := u+delay m
    let i := size ys
    let j := port (i-1) m
    let a := p ^^ follow xs b
    Command (right x u) j true ∧
    Window (right x u) j a (other (first p) (follow xs b)) ∧
    Match (right x v) (i-1) (output second true) 7 ∧
    Trail.Tail (right x v) (i-1) true a ∧
    start (right x (v+4)) ys (!a) := by
  dsimp only
  have h := route xs (.recall n m p::ys) b (loaded _ _)
  have d := send _ _ _ n m p _ (positive ys) (space ys) h
  dsimp only at d
  rw [wait,←Switch.Register.add,←Switch.Register.add,←Switch.Register.add,
    ←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc] at d
  exact d

theorem useAgain (xs ys : List Op) (n m l : Nat) (p b : Bool) (r : Record) :
    let x := seed (xs++ .recall n m p:: .put l r::ys) b
    let i := size (.put l r::ys)
    let j := port (i-1) m
    let u := elapsed xs+delay n
    let v := u+delay m
    let w := v+4
    let a := right x u (j+2)
    right x u j=true ∧
    right x v (i-1)=false ∧
    right x w i=(!a) ∧
    Action x w (size ys) l r (!a) ∧
    (right x (w+delay l) (size ys+5) ^^ right x w (size ys+5))=a := by
  dsimp only
  obtain ⟨f,g,e,_,d⟩ := recall xs (.put l r::ys) n m p b
  have c := d.command
  unfold start at d
  rw [size,tape] at d
  have u := positive ys
  have a := (d.ready (by omega)).act
  have v := e 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at v
  rw [g.1]
  refine ⟨f.1,v,c.1,a,?_⟩
  rw [a.changes.2,Bool.not_not]

end Rule30.WriteChain.Select.Return
