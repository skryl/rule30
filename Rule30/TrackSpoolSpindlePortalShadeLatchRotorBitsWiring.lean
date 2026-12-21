import Rule30.TrackSpoolSpindlePortalShadeLatchRotorBitsField

/-!
Exact positive dependence of the entire initial tape. The first three
pins have fixed locations. Each later operand has exactly two copies.
All other cells, including the preparation for the second eight-state
program, are independent of every operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
open RingScan Carry Shadow.Control Counter Growth
open Quartet.Positive.Weight (gates)
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000

theorem leadForm : Quartet.Closure.Form lead 6372 4769 := by
  have e := (Quartet.Closure.Form.ops (Quartet.selector false)).append
    ((Quartet.Closure.Form.bit true).append (Quartet.Closure.Form.bit true))
  rw [(Quartet.select false false).1,(Quartet.select false false).2.1] at e
  exact e

variable (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
  (k : Nat) (s : Tape)

theorem body :
    Quartet.Closure.prepare (date g 0) (Quartet.Closure.Weighted.body u 0 k s)=
    Rec.concat (Quartet.Positive.Weight.tail u 0 6) (4376*k) (Quartet.Closure.prepare (date g k) s) := by
  have e := (Quartet.Closure.Weighted.shape u 0 k).replace (date g 0) s (Quartet.Positive.Weight.tail u (0+k) 0)
  rw [Quartet.Closure.Weighted.suffix,
    show date g 0+3270*k=date g k by unfold date;omega] at e
  unfold Quartet.Positive.Weight.tail Quartet.Positive.Slot.tape at e
  rw [Quartet.Closure.stock,phaseAt] at e
  exact e

def fixed (g : List Control.Act) :=
  Quartet.Closure.prepare (tick g) (lead (fun _=>false))

theorem layout :
    machine x y z g a u k s =
    Rec.concat (header x y z g a) (edge g)
      (Rec.concat (fixed g) 6372
        (Rec.concat (Quartet.Positive.Weight.tail u 0 6) (4376*k) (Quartet.Closure.prepare (date g k) s))) := by
  change Rec.concat (header x y z g a) (edge g)
    (Quartet.Closure.prepare (tick g) (program u k s))=_
  rw [program,leadForm.replace (tick g) _ (fun _=>false),
    show tick g+4769=date g 0 by unfold date;omega,body]
  rfl

theorem later (j : Nat) : drop (Quartet.Positive.Weight.tail u 0 6) (4376*j)=Quartet.Positive.Weight.tail u j 6 := by
  induction j with
  | zero => rw [Nat.mul_zero,Hidden.zero]
  | succ j ih =>
    have e := Quartet.Positive.Slot.later gates u j (by rw [Quartet.Positive.Weight.tick])
    rw [Quartet.Positive.Weight.width] at e
    rw [Nat.mul_succ,Rec.split,ih]
    exact e

theorem field (j r : Nat) (l : j<k) (w : r<4376) :
    machine x y z g a u k s (site g j+r)=
      if r=222 ∨ r=225 then u j else Quartet.Positive.Slot.template gates r := by
  rw [layout,site,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    Rec.concat,if_pos (by omega),
    show edge g+6372+4376*j+r-edge g-6372=4376*j+r by omega]
  exact (congrFun (later u j) r).trans
    (Quartet.Positive.Slot.encoded gates u j r (by rw [Quartet.Positive.Weight.width];exact w))

def stencil (x y z : Bool) (g : List Control.Act) (a : Query)
    (u : Quartet.Positive.Bits) (k : Nat) (s : Tape) (j : Nat) :=
  if j<edge g then
    if j=4 ∨ j=7 ∨ j=8 ∨ j=12 ∨ j=13 then x
    else if j=9 ∨ j=10 then y
    else if j=3 ∨ j=5 ∨ j=6 then z
    else header false false false g a j
  else if j<site g 0 then fixed g (j-edge g)
  else if j<site g k then
    let r := (j-site g 0)%4376
    if r=222 ∨ r=225 then u ((j-site g 0)/4376)
    else Quartet.Positive.Slot.template gates r
  else Quartet.Closure.prepare (date g k) s (j-site g k)

theorem projection (j : Nat) : machine x y z g a u k s j=stencil x y z g a u k s j := by
  rw [stencil]
  by_cases h : j<edge g
  · rw [if_pos h,layout,Rec.concat,if_pos h,fields]
  rw [if_neg h]
  by_cases l : j<site g 0
  · rw [if_pos l,layout,Rec.concat,if_neg h,Rec.concat,if_pos (by unfold site at l;omega)]
  rw [if_neg l]
  by_cases w : j<site g k
  · rw [if_pos w]
    have e := field x y z g a u k s ((j-site g 0)/4376) ((j-site g 0)%4376)
      (by unfold site at *;omega) (by omega)
    rw [show site g ((j-site g 0)/4376)+(j-site g 0)%4376=j by unfold site at *;omega] at e
    exact e
  rw [if_neg w,layout,Rec.concat,if_neg h,Rec.concat,if_neg (by unfold site at *;omega),
    Rec.concat,if_neg (by unfold site at *;omega),
    show j-edge g-6372-4376*k=j-site g k by unfold site;omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
