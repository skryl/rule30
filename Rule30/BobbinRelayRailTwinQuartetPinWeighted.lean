import Rule30.BobbinRelayRailTwinQuartetPinRun
import Rule30.BobbinRelayRailTwinQuartetPinWeight
import Rule30.BobbinRelayRailTwinQuartetPinChoice

/-!
Positive commands followed by live count updates. One periodic
initial row makes the control alternate forever, giving one new
pulse in every two instructions. The proof also covers arbitrary
finite or infinite variations in the operand stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 6000

variable {x : Tape} {n i t k : Nat} {a : Bool} {j : Label} {z : Slot.Code} {f : Bits}

theorem bitAt (h : AtLabel x n i j) (d : drop x n=Stream.deck (Slot.putBit a z) 0 0) :
    AtLabel (steps x 1965) (n+2626) i (act a j) ∧
    drop (steps x 1965) (n+2626)=Stream.deck z 0 0 :=
  openSlot h (d.trans (Slot.logical _ _))

namespace Choice

theorem scheduled {l h : Script} (p : ∀k,Perm (l k)) (q : ∀k,Perm (h k))
    (r : AtLabel x n i j) (d : drop x n=stock (program l h f) 0 0) (k : Nat) :
    AtLabel (steps x (21615*k)) (n+28886*k) i (reached l h f j k) ∧
    drop (steps x (21615*k)) (n+28886*k)=stock (program l h f) (11*k) 0 := by
  have e := every r d (11*k)
  rw [run _ _ p q,show 1965*(11*k)=21615*k by omega,
    show 2626*(11*k)=28886*k by omega] at e
  exact e

end Choice

namespace Weight

theorem enter (r : AtLabel x n i (input a false)) (d : drop x n=Stream.deck (program f) 0 0) :
    AtLabel (steps x 3930) (n+5252) i (value a) ∧
    drop (steps x 3930) (n+5252)=tail f 0 0 := by
  rw [program] at d
  obtain ⟨h,e⟩ := bitAt r d
  have q := bitAt h e
  rw [start,←steps_add,Nat.add_assoc] at q
  exact q

theorem instruction (r : AtLabel x n i (value a)) (d : drop x n=tail f k 0) :
    AtLabel (steps x 3270) (n+4376) (i+(a ^^ f k).toNat) (value (a ^^ f k)) ∧
    drop (steps x 3270) (n+4376)=tail f (k+1) 0 := by
  rw [tail,Slot.tape,Slot.unfold_code,Slot.layer] at d
  obtain ⟨h,e⟩ := bitAt r d
  rw [Stream.preload] at e
  have q := execute gates h e
  rw [tick,width,(update _ _).1,(update _ _).2,←steps_add,Nat.add_assoc] at q
  exact q

theorem run (r : AtLabel (steps x t) n i (input a false))
    (d : drop (steps x t) n=Stream.deck (program f) 0 0) (k : Nat) :
    AtLabel (steps x (tickAt t k)) (ray n k) (i+tally f a k) (value (parity f a k)) ∧
    drop (steps x (tickAt t k)) (ray n k)=tail f k 0 := by
  induction k with
  | zero =>
    have h := enter r d
    rw [←steps_add] at h
    exact h
  | succ k ih =>
    have h := instruction ih.1 ih.2
    rw [←steps_add,show tickAt t k+3270=tickAt t (k+1) by unfold tickAt;omega,
      show ray n k+4376=ray n (k+1) by unfold ray;omega,
      Nat.add_assoc i,←parity] at h
    exact h

theorem actual (a : Bool) (f : Bits) (k : Nat) :
    AtLabel (steps (seed a f) (tickAt 891 k)) (ray 1223 k) (tally f a k) (value (parity f a k)) ∧
    drop (steps (seed a f) (tickAt 891 k)) (ray 1223 k)=tail f k 0 := by
  obtain ⟨p,d⟩ := Port.launch a false (Stream.deck (program f) 0 0)
  have h := run p d k
  rw [Nat.zero_add] at h
  exact h

theorem autonomous (a : Bool) (k : Nat) :
    AtLabel (steps (seed a high) (4821+6540*k)) (6475+8752*k) k (value a) ∧
    drop (steps (seed a high) (4821+6540*k)) (6475+8752*k)=tail high 0 0 := by
  have h := actual a high (2*k)
  rw [(alternating a k).1,(alternating a k).2,
    show tickAt 891 (2*k)=4821+6540*k by unfold tickAt;omega,
    show ray 1223 (2*k)=6475+8752*k by unfold ray;omega] at h
  exact h

end Weight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
