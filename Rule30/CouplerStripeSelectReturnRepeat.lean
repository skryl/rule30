import Rule30.CouplerStripeSelectReturnProgram

/-! After k copies of the reset pair the independent input bit still selects the destination of a final operation. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

def copies : Nat → List Op
  | 0 => []
  | k+1 => .recall 0 0 true::copies k

theorem passes (k : Nat) (b : Bool) : follow (copies k) b=b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [copies,follow,ih]
    cases b <;> rfl

theorem width (k : Nat) (xs : List Op) : size (copies k++xs)=size xs+255*↑k := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,List.cons_append,size,place,port,port,ih,delay]
    omega

theorem dates (k : Nat) : elapsed (copies k)=132*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,elapsed,ih,ticks,wait,delay]
    omega

theorem relay (k : Nat) (r : Record) (ys : List Op) (b : Bool) :
    let x := seed (copies k++ .put 0 r::ys) b
    Action x (132*k) (size ys) 0 r b := by
  have a := route (copies k) (.put 0 r::ys) b (loaded _ _)
  rw [dates,passes,start,size,tape] at a
  have u := positive ys
  exact (a.ready (by omega)).act

theorem distinguish (k : Nat) (r : Record) (ys : List Op) :
    let xs := copies k++ .put 0 r::ys
    let x := seed xs false
    let y := seed xs true
    let t := 132*k+64
    let j := size ys
    (∀i,(x i ^^ y i)=decide (i=size xs)) ∧
    (right x t (j+2) ^^ right y t (j+2))=true ∧
    (right x t (j+5) ^^ right y t (j+5))=true := by
  dsimp only
  have u := (relay k r ys false).memory
  have v := (relay k r ys true).memory
  change Window (right _ (132*k+64)) _ _ _ at u v
  rw [u.1,v.1,u.2.2.2.1,v.2.2.2.1]
  refine ⟨only _,?_⟩
  simp [left,other]

end Rule30.WriteChain.Select.Return
