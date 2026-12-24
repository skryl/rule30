import Rule30.CouplerStripeSelectRearmField

/-! The entire western half-line returns after six westward
ticks. All later receiver outputs leave this invariant intact. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3000000
open Switch.Register (right west)
open Carrier (ray Agree)
open Plan.Packed (pack pack_bit)

def whole (f : Bool) := pack (fun i => wall f (-140+↑i)) 140

theorem checked (f : Bool) : (evolve (whole f) 6)%2^128=patch f := by
  decide +revert +kernel

theorem all (f : Bool) : Match (wall f) (-140) (whole f) 140 := by
  intro k u
  rw [whole,pack_bit,decide_eq_true u,Bool.true_and]

theorem cycle (f : Bool) : Agree (-1) (ray (wall f) 6) (wall f) := by
  intro j l
  by_cases q : j≤ -129
  · rw [(exterior f).after 6 j q,back,exterior f _ q]
  let k := (j+128).toNat
  have h := congrArg (fun z : Nat => z.testBit k) (checked f)
  dsimp only at h
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by unfold k;omega),Bool.true_and,
    ←sound (all f) 6 k (by unfold k;omega),west,
    show (-140:Int)+↑k+2*↑(6:Nat)=j by unfold k;omega] at h
  rw [h,wall,if_neg (by omega)]

def tag (f : Bool) : Nat := if f then 0x7a482 else 0x7a5da

def mark (x : Row) (j : Int) (f : Bool) := Match x (j-20) (tag f) 20

theorem marked (f : Bool) : mark (wall f) 0 f := by
  have check (v : Bool) (k : Fin 20) :
      wall v (0-20+↑k.val)=(tag v).testBit k.val := by decide +revert +kernel
  intro k l
  exact check f ⟨k,l⟩

theorem high (f : Bool) : (tag f).testBit 18=true := by decide +revert +kernel

theorem seen {x : Row} {j : Int} {f : Bool} (h : mark x j f) : x (j-2)=true := by
  rw [show j-2=j-20+↑(18:Nat) by omega,h 18 (by decide),high]

theorem literal (f : Bool) : wall f (-10)=true ∧ wall f (-6)=false := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Rearm
