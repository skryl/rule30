import Rule30.BobbinLogicReturnTransferBarrier

/-! The conversion delay cannot even vary within a bounded range if
the desired countdown grows to infinity. Apply this directly to the
arbitrary-digit readout of the transfer loop. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Affine (Form)
set_option Elab.async false

variable {p : Digit} {g : Form} {x y i j : Nat}

theorem tooEarly (u v : State) (a : Fires (turns u i) x) (b : Fires (turns v j) y)
    (l : j≤i+15*x+1) (r : i+15*x+1≤j+15*y) :
    (turns u (i+15*x+1)).write≠(turns v (i+15*x+1)).write := by
  let t := i+15*x+1
  have h : (turns v t).write=4 := by
    have z := b.1 (t-j) (by unfold t;omega)
    rw [←turns.add,Nat.add_sub_of_le l] at z
    exact z
  rw [show (turns v (i+15*x+1)).write=4 from h,Nat.add_assoc,turns.add]
  exact a.2

theorem impossible (p : Digit) (g : Form) (B : Nat) (f : Nat → Nat)
    (large : ∀k,∃N,∀n,N≤n → k≤f n) :
    ¬(∀n,∃j,j≤B ∧ Fires (turns (Affine.input p g n) j) (f n)) := by
  intro h
  obtain ⟨n,c⟩ := large B
  have d := c n (Nat.le_refl _)
  obtain ⟨i,l,a⟩ := h n
  let e := i+15*f n+1
  obtain ⟨m,b⟩ := large e
  have z : m≤5^e*m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have w := b (n+5^e*m) (by omega)
  obtain ⟨j,k,r⟩ := h (n+5^e*m)
  exact tooEarly _ _ a r (by omega) (by unfold e at *;omega)
    (same p g n m e e (by omega)).symm

theorem noBoundedDelay (p : Digit) (g : Form) (B : Nat) :
    ¬(∀n,∃j,j≤B ∧ ∃d x m s,ready d n ∧ turns (Affine.input p g n) j=state d x m s) := by
  intro h
  apply impossible p g B id (fun k => ⟨k,fun n e => e⟩)
  intro n
  obtain ⟨j,l,d,x,m,s,r,e⟩ := h n
  exact ⟨j,l,by rw [e];exact fires r x m s⟩

theorem readoutBarrier (p d : Digit) (w : Tape) (B : Nat) :
    ¬(∀n,∃j,j≤B ∧ Fires (turns ⟨p,Reel.ticks d n++w⟩ j) n) :=
  impossible p (.pair (.run [d]) (.fixed w)) B id (fun k => ⟨k,fun _ e => e⟩)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
