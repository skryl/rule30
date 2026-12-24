import Rule30.CouplerStripeBankShape
import Rule30.CouplerStripeBankMarks

/-! Two disjoint 32-cell blocks. Each address sets one position irrespective of the value of the other address. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def placement (w a b : Nat) := initial w (2*a) (2*b+1)

variable {w : Nat}

theorem source (p : 2≤w) (a b : Nat) :
    Packet.Has (ray (placement w a b) 15) (left w a-30) 32 (bits false) := by
  have f : 82≤left w a := far p _
  have g := separate p a b
  apply template _ _ _ (aligned _ _)
  intro i l u
  try unfold left at *
  try unfold right at *
  rw [placement,marks _ _ _ _ (by omega)]
  change (if i=left w a ∨ i=right w b+1 then true else _)=
    (if i=left w a+0 then true else _)
  simp only [or_iff_left (by unfold right;omega : i≠right w b+1),Int.add_zero]

theorem guard (p : 2≤w) (a b : Nat) :
    Packet.Has (ray (placement w a b) 15) (right w b-30) 32 (bits true) := by
  have f : 82≤right w b := far p _
  have g := separate p a b
  apply template _ _ _ (aligned _ _)
  intro i l u
  try unfold left at *
  try unfold right at *
  rw [placement,marks _ _ _ _ (by omega)]
  change (if i=left w a ∨ i=right w b+1 then true else _)=
    (if i=right w b+1 then true else _)
  simp only [or_iff_right (by unfold left;omega : i≠left w a)]

theorem outside (w a b : Nat) (i : Int) (l : 10<i)
    (u : ¬(left w a-30≤i ∧ i≤left w a+1))
    (v : ¬(right w b-30≤i ∧ i≤right w b+1)) :
    ray (placement w a b) 15 i=false := by
  have e : Stripe.Match (placement w a b) Dock.background i (1+2*15) := by
    intro j r h
    rw [placement,marks _ _ _ _ (by omega),if_neg]
    change ¬(j=left w a ∨ j=right w b+1)
    omega
  rw [Stripe.cone (m:=1) (t:=15) e i (by omega) (by omega)]
  have q : ray Dock.background 4=Stripe.blank := by
    funext j
    rw [ray,Dock.background,Stripe.offsetRun,Stripe.offset,Stripe.offset,Forge.carrier]
    rfl
  rw [show 15=4+11 from rfl,Stripe.rayAdd,q]
  exact Stripe.finiteRay (a:=0) (m:=0) (x:=Stripe.blank) (fun _ _ => rfl) 11 i (by omega)

end Rule30.WriteChain.Bank
