import Rule30.CouplerStripeDockStation

/-! Both the silent receiver and all finite sparse codes have
the same periodic exteriors. A nonempty message can change exactly
one initial cell. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def background : Row := offset carrier (-10)

def bounded (p : Code) (w : Nat) := ∀j>w,p j=(false,false)

def edge (m w : Nat) := 22+12*m+12*w

theorem originAt (m : Nat) : source 1 m=10+12*↑m := by
  unfold source writeTime date
  rw [Splice.position]
  omega

theorem cell (p : Code) (m : Nat) (i : Int) (h : source 1 m≤i) :
    let j := i-source 1 m
    field p m i=if j%12=0 then (p (j/12).toNat).1
      else if j%12=1 then (p (j/12).toNat).2 else background i := by
  rw [field,if_neg (by omega),Relay.row,offset]
  let v := 5+(i-source 1 m)+Relay.start 0
  have a : v-17=i-source 1 m := by unfold v Relay.start;omega
  have b : base v=background i := by
    rw [base,if_neg (by omega),if_neg (by omega),background,offset,carrier,carrier]
    exact congrArg (fun k : Int => decide (k=2 ∨ k=4))
      (show (v-11)%6=(i+ -10)%6 by rw [originAt] at a;omega)
  change wire p v=_
  simp only [wire,a,b,if_neg (show ¬i-source 1 m<0 by omega)]

theorem literal (p : Code) (m j : Nat) :
    let z := source 1 m+12*↑j
    field p m z=(p j).1 ∧ field p m (z+1)=(p j).2 := by
  dsimp only
  rw [cell _ _ _ (by omega),cell _ _ _ (by omega)]
  rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),
    show ((source 1 m+12*↑j-source 1 m)/12).toNat=j by omega,
    show ((source 1 m+12*↑j+1-source 1 m)/12).toNat=j by omega]
  exact ⟨rfl,rfl⟩

theorem east {p : Code} {w : Nat} (h : bounded p w) (m : Nat) :
    Tail (field p m) background (edge m w) := by
  intro i l
  have a : ↑(edge m w)=source 1 m+12*↑(w+1:Nat) := by rw [originAt];unfold edge;omega
  have c (g : (i-source 1 m)%12=0 ∨ (i-source 1 m)%12=1) : background i=false := by
    rw [originAt] at g
    simp [background,offset,carrier];omega
  rw [cell p m i (by omega)]
  rw [h _ (by omega)]
  split
  · next l => exact (c (Or.inl l)).symm
  split
  · next l => exact (c (Or.inr l)).symm
  rfl

theorem vanish {p : Code} {w : Nat} (h : bounded p w) (m : Nat) :
    Tail (ray (field p m) 4) Stripe.blank (edge m w) := by
  intro i l
  rw [Stripe.rayTail (east h m) 4 i l,ray,background,Stripe.offsetRun,offset,offset,Forge.carrier]
  rfl

def quiet (r : Bits) : Code := fun i => if i=0 then r else (false,false)
def emit (r : Bits) (a : Nat) : Code :=
  fun i => if i=0 then r else (decide (i=a+2),false)
def remote (m a : Nat) := source 1 m+12*↑(a+2:Nat)

theorem one (r : Bits) (m a : Nat) (i : Int) :
    field (emit r a) m i=
    if i=remote m a then true else field (quiet r) m i := by
  by_cases h : i=remote m a
  · rw [if_pos h,h,remote,(literal _ _ _).1,emit,if_neg (by omega),decide_eq_true rfl]
  rw [if_neg h]
  by_cases l : i<source 1 m
  · rw [field,if_pos l,field,if_pos l]
    rfl
  rw [cell _ _ _ (by omega),cell _ _ _ (by omega)]
  by_cases z : (i-source 1 m)%12=0
  · have a : ((i-source 1 m)/12).toNat≠a+2 := by unfold remote at h;omega
    rw [if_pos z,if_pos z,emit,quiet,decide_eq_false a]
  rw [if_neg z,if_neg z]
  split
  · rw [emit,quiet]
    split <;> rfl
  rfl

end Rule30.WriteChain.Dock
