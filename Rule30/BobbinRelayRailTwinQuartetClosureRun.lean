import Rule30.BobbinRelayRailTwinQuartetClosureForm
import Rule30.BobbinRelayRailTwinQuartetPinWeighted

/-! The weighted instruction stream with an arbitrary terminal field. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Closure.Weighted
open RingScan Carry Shadow.Control Counter Growth
open Positive.Weight (parity tally gates)
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 5000

variable {x s : Tape} {n i k j : Nat} {a b : Bool} {f : Positive.Bits}

theorem instruction (h : AtLabel x n i (Positive.Weight.value a))
    (d : drop x n=bit b (load gates s)) :
    AtLabel (steps x 3270) (n+4376) (i+(a ^^ b).toNat) (Positive.Weight.value (a ^^ b)) ∧
    drop (steps x 3270) (n+4376)=s := by
  obtain ⟨r,q⟩ := Positive.openSlot (b:=b) (s:=load gates s) h d
  have p := execute gates r q
  rw [Positive.Weight.tick,Positive.Weight.width,(Positive.Weight.update _ _).1,
    (Positive.Weight.update _ _).2,←steps_add,Nat.add_assoc] at p
  exact p

theorem chain (h : AtLabel x n (i+tally f a k) (Positive.Weight.value (parity f a k)))
    (d : drop x n=body f k j s) :
    AtLabel (steps x (3270*j)) (n+4376*j) (i+tally f a (k+j))
      (Positive.Weight.value (parity f a (k+j))) ∧
    drop (steps x (3270*j)) (n+4376*j)=s := by
  induction j generalizing k x n with
  | zero => exact ⟨h,d⟩
  | succ j ih =>
    rw [body] at d
    obtain ⟨r,q⟩ := instruction h d
    rw [Nat.add_assoc i] at r
    have p := ih (k:=k+1) (x:=steps x 3270) (n:=n+4376) r q
    rw [←steps_add,show 3270+3270*j=3270*(j+1) by omega,
      show n+4376+4376*j=n+4376*(j+1) by omega,show k+1+j=k+(j+1) by omega] at p
    exact p

theorem run (h : AtLabel x n i (input a false)) (d : drop x n=field f j s) :
    AtLabel (steps x (3930+3270*j)) (n+(5252+4376*j)) (i+tally f a j)
      (Positive.Weight.value (parity f a j)) ∧
    drop (steps x (3930+3270*j)) (n+(5252+4376*j))=s := by
  rw [field,bit,bit] at d
  obtain ⟨p,t⟩ := Positive.openSlot h d
  obtain ⟨r,q⟩ := Positive.openSlot p t
  rw [Positive.Weight.start] at r
  have e := chain (k:=0) (a:=a) (i:=i) r q
  rw [Nat.zero_add,←steps_add,←steps_add,
    show 1965+(1965+3270*j)=3930+3270*j by omega,
    show n+2626+2626+4376*j=n+(5252+4376*j) by omega] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Closure.Weighted
